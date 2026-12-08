#!/usr/bin/env python3
"""Auditor de la ventana de Pell-3 (H, K) del hito H56.

  python3 -B scripts/ventana_pell3_h56.py --verificar
  python3 -B scripts/ventana_pell3_h56.py --emitir-publicacion
  python3 -B scripts/ventana_pell3_h56.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python. Recalcula desde cero, y con aritmetica exacta, el contenido
del modulo `VentanaPell3ClasificacionOrbitaUnidadH56.lean`:

  * `parMu n = (a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`, `mu = 2 + sqrt 3`;
  * `eval H K n = H b_n + K a_n`;
  * la accion `mu (H, K) = (2H + 3K, H + 2K)`;

y comprueba, sobre una rejilla entera de funcionales `H + K sqrt 3` con
`H > 0` y `H^2 - 3 K^2 > 0`:

  1. la ley de desplazamiento `eval (mu (H,K)) n = eval (H,K) (n+1)`;
  2. la conservacion de la norma `H^2 - 3 K^2` bajo `mu`;
  3. el criterio exacto de signo para `K < 0`:
     `0 < eval H K n  <=>  (-K) a_n < H b_n`;
  4. la monotonia estricta del cociente `a_n / b_n`, con diferencia entera
     exactamente `1` (la norma de Pell);
  5. la clasificacion completa: los indices con `eval <= 0` forman un prefijo
     inicial y, para `K < 0`, el primer indice bueno `N` cumple `N <= -K + 1`;
  6. el contraejemplo `(H,K) = (2,-1)` se anula en `n = 1` y es el
     desplazamiento del borde trivial `(1,0)`.

Cada clausula es falsable: un solo contraejemplo hace RC 1 y el JSON no se
escribe. La salida `EVIDENCIA_VENTANA_PELL3_H56.json` es determinista (sin
timestamps): dos corridas seguidas son byte a byte iguales.
"""
import hashlib
import json
import sys

ESQUEMA = "ventana-pell3-h56-v1"
EVIDENCIA = "EVIDENCIA_VENTANA_PELL3_H56.json"
PUBLICACION = "PUBLICACION_H56.json"
ARCHIVOS_PUBLICACION_H56 = (
    "FormalizacionMonotile/Topologia/VentanaPell3ClasificacionOrbitaUnidadH56.lean",
    "FormalizacionMonotile.lean",
    "scripts/ventana_pell3_h56.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_VENTANA_PELL3_H56.json",
)


def par_mu(n):
    """Par `(a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`; enteros puros."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


def eval_hk(H, K, n):
    """`H b_n + K a_n`, la evaluacion por arriba del funcional."""
    a, b = par_mu(n)
    return H * b + K * a


def mu_hk(H, K):
    """Accion de `mu = 2 + sqrt 3` sobre `(H, K)`."""
    return 2 * H + 3 * K, H + 2 * K


def norma(H, K):
    """Norma del anillo: `H^2 - 3 K^2`."""
    return H * H - 3 * (K * K)


def canonico(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False,
                      sort_keys=True)


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sha256_archivo(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for bloque in iter(lambda: fh.read(1 << 20), b""):
            h.update(bloque)
    return h.hexdigest()


def auditar(HMAX=60, KMAX=40, NMAX=70):
    """Recorre la rejilla y acumula comprobaciones; devuelve el dict de evidencia."""
    pares = 0
    comprobaciones = 0
    desplazamientos = 0
    normas = 0
    criterios = 0
    ratios = 0
    clasificaciones = 0
    prefijos = 0
    umbrales = 0
    iterados = 0
    peor_primero = None      # mayor `N` observado (indice del primer bueno)
    testigos = []

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, KMAX + 1):
            if norma(H, K) <= 0:
                continue
            pares += 1

            # 1. Ley de desplazamiento y 2. norma.
            for n in range(0, NMAX):
                mh, mk = mu_hk(H, K)
                if eval_hk(mh, mk, n) != eval_hk(H, K, n + 1):
                    raise SystemExit(
                        f"FALLA desplazamiento en H={H} K={K} n={n}")
                desplazamientos += 1
                comprobaciones += 1
            if norma(*mu_hk(H, K)) != norma(H, K):
                raise SystemExit(f"FALLA norma en H={H} K={K}")
            normas += 1
            comprobaciones += 1

            # 3. Criterio exacto de signo (K < 0).
            if K < 0:
                for n in range(0, NMAX):
                    a, b = par_mu(n)
                    izquierda = 0 < eval_hk(H, K, n)
                    derecha = (-K) * a < H * b
                    if izquierda != derecha:
                        raise SystemExit(
                            f"FALLA criterio en H={H} K={K} n={n}")
                    criterios += 1
                    comprobaciones += 1

            # 4. Cociente estrictamente decreciente y diferencia 1.
            for n in range(0, NMAX):
                a, b = par_mu(n)
                a1, b1 = par_mu(n + 1)
                if not (a1 * b < a * b1):
                    raise SystemExit(
                        f"FALLA monotonía de cociente en n={n}")
                if a * b1 - a1 * b != 1:
                    raise SystemExit(
                        f"FALLA diferencia de cociente en n={n}")
                ratios += 1
                comprobaciones += 1

            # 5. Clasificacion: prefijo malo, primer bueno y umbral.
            valores = [eval_hk(H, K, n) for n in range(0, NMAX)]
            buenos = [n for n, v in enumerate(valores) if v > 0]
            if not buenos:
                raise SystemExit(
                    f"FALLA sin indice bueno en H={H} K={K}")
            primero = buenos[0]
            if buenos != list(range(primero, NMAX)):
                raise SystemExit(
                    f"FALLA el conjunto bueno no es tramo final en H={H} K={K}")
            for n in range(0, primero):
                if valores[n] > 0:
                    raise SystemExit(
                        f"FALLA prefijo malo en H={H} K={K} n={n}")
            prefijos += 1
            if primero > 0:
                testigos.append({"H": H, "K": K, "primer_bueno": primero,
                                 "eval_previo": valores[primero - 1]})
            if peor_primero is None or primero > peor_primero:
                peor_primero = primero
            if K < 0:
                if primero > -K + 1:
                    raise SystemExit(
                        f"FALLA cota del primer bueno en H={H} K={K}: "
                        f"{primero} > {-K + 1}")
                for n in range(-K + 1, NMAX):
                    if valores[n] <= 0:
                        raise SystemExit(
                            f"FALLA umbral en H={H} K={K} n={n}")
                umbrales += 1
            clasificaciones += 1
            comprobaciones += 1

    # 6. Contraejemplo (2,-1) y su lectura como desplazamiento de (1,0).
    if eval_hk(2, -1, 1) != 0:
        raise SystemExit("FALLA contraejemplo: eval(2,-1,1) != 0")
    if mu_hk(1, 0) != (2, 1):
        raise SystemExit("FALLA: mu(1,0) != (2,1)")
    # (2,-1) es la preimagen de (1,0): mu(2,-1) = (1,0).
    if mu_hk(2, -1) != (1, 0):
        raise SystemExit("FALLA: mu(2,-1) != (1,0)")
    if eval_hk(1, 0, 0) != 0:
        raise SystemExit("FALLA: eval(1,0,0) != 0")
    comprobaciones += 4

    # 7. Iteracion: mu^k desplaza k posiciones y conserva la norma.
    for H in range(1, 13):
        for K in range(-8, 9):
            if norma(H, K) <= 0:
                continue
            for k in range(0, 6):
                ph, pk = H, K
                for _ in range(k):
                    ph, pk = mu_hk(ph, pk)
                for n in range(0, 25):
                    if eval_hk(ph, pk, n) != eval_hk(H, K, n + k):
                        raise SystemExit(
                            f"FALLA iterado H={H} K={K} k={k} n={n}")
                    iterados += 1
                    comprobaciones += 1
                if norma(ph, pk) != norma(H, K):
                    raise SystemExit(
                        f"FALLA norma iterada H={H} K={K} k={k}")

    testigos.sort(key=lambda t: (-t["primer_bueno"], t["H"], t["K"]))
    return {
        "esquema": ESQUEMA,
        "aritmetica": "int exacto; sin float; sin red",
        "rejilla": {"H_max": HMAX, "K_abs_max": KMAX, "n_max": NMAX},
        "pares": pares,
        "comprobaciones": comprobaciones,
        "desplazamientos": desplazamientos,
        "normas": normas,
        "criterios": criterios,
        "ratios": ratios,
        "clasificaciones": clasificaciones,
        "prefijos": prefijos,
        "umbrales": umbrales,
        "iterados": iterados,
        "peor_primer_bueno": peor_primero,
        "contraejemplo": {"H": 2, "K": -1, "n": 1, "eval": 0,
                          "preimagen_de": [1, 0],
                          "mu_del_contraejemplo": [1, 0]},
        "testigos_prefijo": testigos[:12],
        "veredicto": "CONFIRMADA",
    }


def emitir_evidencia():
    ev = auditar()
    texto = canonico(ev) + "\n"
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"VENTANA-H56: {ev['pares']} pares, {ev['comprobaciones']} "
          f"comprobaciones, peor primer bueno {ev['peor_primer_bueno']}, "
          f"veredicto {ev['veredicto']}")
    return 0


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
        raise SystemExit("PUBLICACION-H56: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H56}
    obj = {
        "esquema": "publicacion-h56-v1",
        "hito": "H56",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "ventana_pell3_orbita": {
            "veredicto": ev["veredicto"],
            "pares": ev["pares"],
            "comprobaciones": ev["comprobaciones"],
            "peor_primer_bueno": ev["peor_primer_bueno"],
            "contraejemplo": ev["contraejemplo"],
            "leyes": [
                "eval (mu (H,K)) n = eval (H,K) (n+1)",
                "norma (mu (H,K)) = norma (H,K)",
                "0 < eval H K n <=> (-K) a_n < H b_n  (K<0)",
                "a_n b_{n+1} - a_{n+1} b_n = 1",
                "los indices malos forman un prefijo inicial; N <= -K+1",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H56: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H56.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H56.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h56-v1" or obj.get("hito") != "H56":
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
    bloque = obj.get("ventana_pell3_orbita", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares") != ev["pares"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload de la ventana no coincide")
        return 1
    print(f"PUBLICACION-H56: OK ({conteos['modulos']} modulos, "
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
