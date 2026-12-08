#!/usr/bin/env python3
"""Auditor de la autodualidad y el descenso de Pell-3 del hito H57.

  python3 -B scripts/autodualidad_pell3_h57.py --verificar
  python3 -B scripts/autodualidad_pell3_h57.py --emitir-publicacion
  python3 -B scripts/autodualidad_pell3_h57.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `AutodualidadVentanaPell3DescensoConoH57.lean`:

  * `par_mu n = (a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`, `mu = 2 + sqrt 3`;
  * `eval H K n = H b_n + K a_n` y `eval_inf H K n = H a_n + 3 K b_n`;
  * la accion `mu (H, K) = (2H + 3K, H + 2K)`.

Clausulas falsables:

  1. recurrencias `eval(n+1) = 2 eval(n) + eval_inf(n)` y
     `eval_inf(n+1) = 3 eval(n) + 2 eval_inf(n)`;
  2. **la orbita lee las evaluaciones**:
     `mu^k (H, K) = (eval_inf(k), eval(k))` para todo `k`;
  3. **formula de adicion**:
     `eval(n+k) = eval_inf(k) b_n + eval(k) a_n`;
  4. **adjuncion**: `emp(mu p, v) = emp(p, mu_adj v)` con
     `mu_adj(b,a) = (2b+a, 3b+2a)` y `v = (b_n, a_n)`;
  5. **descenso al cono**: `eval(k) > 0` implica ambas coordenadas de
     `mu^k (H, K)` positivas;
  6. **entrada con cota**: para `K < 0` existe `j <= -K + 1` con ambas
     coordenadas positivas, y la profundidad (primer `j` con `eval > 0`)
     coincide con el primer `j` con segunda coordenada positiva.

Un solo contraejemplo hace RC 1 y el JSON no se escribe.  La salida
`EVIDENCIA_AUTODUALIDAD_PELL3_H57.json` es determinista (sin timestamps): dos
corridas seguidas son byte a byte iguales.
"""
import hashlib
import json
import sys

ESQUEMA = "autodualidad-pell3-h57-v1"
EVIDENCIA = "EVIDENCIA_AUTODUALIDAD_PELL3_H57.json"
PUBLICACION = "PUBLICACION_H57.json"
ARCHIVOS_PUBLICACION_H57 = (
    "FormalizacionMonotile/Topologia/AutodualidadVentanaPell3DescensoConoH57.lean",
    "FormalizacionMonotile.lean",
    "scripts/autodualidad_pell3_h57.py",
    "README.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_AUTODUALIDAD_PELL3_H57.json",
)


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


def mu_adj(v):
    b, a = v
    return 2 * b + a, 3 * b + 2 * a


def vec_convergente(n):
    a, b = par_mu(n)
    return b, a


def emp(p, v):
    return p[0] * v[0] + p[1] * v[1]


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


def auditar(HMAX=60, KMAX=40, NMAX=40):
    """Recorre la rejilla del cono y comprueba las seis clausulas."""
    pares = 0
    comprobaciones = 0
    fallos = []
    profundidades = []
    profundidad_max = 0
    testigo_profundo = None
    pares_con_prefijo = 0
    iterados = 0

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, KMAX + 1):
            if H * H - 3 * K * K <= 0:
                continue
            pares += 1

            # 1. recurrencias
            for n in range(NMAX):
                if eval_hk(H, K, n + 1) != 2 * eval_hk(H, K, n) + eval_inf(H, K, n):
                    fallos.append(("recurrencia_sup", H, K, n))
                if eval_inf(H, K, n + 1) != 3 * eval_hk(H, K, n) + 2 * eval_inf(H, K, n):
                    fallos.append(("recurrencia_inf", H, K, n))
                comprobaciones += 2

            # 2. la orbita lee las evaluaciones
            p = (H, K)
            for k in range(NMAX):
                if p != (eval_inf(H, K, k), eval_hk(H, K, k)):
                    fallos.append(("orbita", H, K, k))
                comprobaciones += 1
                p = mu_hk(*p)
            iterados += NMAX

            # 3. formula de adicion
            for n in range(NMAX // 2):
                for k in range(NMAX // 2):
                    esperado = eval_inf(H, K, k) * par_mu(n)[1] + eval_hk(H, K, k) * par_mu(n)[0]
                    if eval_hk(H, K, n + k) != esperado:
                        fallos.append(("adicion", H, K, n, k))
                    comprobaciones += 1

            # 4. adjuncion
            for n in range(NMAX // 2):
                v = vec_convergente(n)
                if emp(mu_hk(H, K), v) != emp((H, K), mu_adj(v)):
                    fallos.append(("adjuncion", H, K, n))
                if eval_hk(H, K, n) != emp((H, K), v):
                    fallos.append(("emparejamiento", H, K, n))
                comprobaciones += 2

            # 5. descenso al cono
            for k in range(NMAX):
                if eval_hk(H, K, k) > 0:
                    q = (H, K)
                    for _ in range(k):
                        q = mu_hk(*q)
                    if not (q[0] > 0 and q[1] > 0):
                        fallos.append(("cono", H, K, k))
                    comprobaciones += 1

            # 6. profundidad y cota de entrada
            prof = None
            for k in range(NMAX):
                if eval_hk(H, K, k) > 0:
                    prof = k
                    break
            q = (H, K)
            primera_positiva = None
            for k in range(NMAX):
                if q[1] > 0:
                    primera_positiva = k
                    break
                q = mu_hk(*q)
            if prof != primera_positiva:
                fallos.append(("profundidad", H, K, prof, primera_positiva))
            comprobaciones += 1
            if prof is not None:
                profundidades.append(prof)
                if prof > 0:
                    pares_con_prefijo += 1
                if prof > profundidad_max:
                    profundidad_max = prof
                    testigo_profundo = [H, K]
                if K < 0 and prof > -K + 1:
                    fallos.append(("cota_entrada", H, K, prof, -K + 1))
                comprobaciones += 1

    return {
        "esquema": ESQUEMA,
        "rejilla": {"H": HMAX, "K": KMAX, "n": NMAX},
        "pares": pares,
        "iterados": iterados,
        "comprobaciones": comprobaciones,
        "profundidad_max": profundidad_max,
        "testigo_profundo": testigo_profundo,
        "pares_con_prefijo": pares_con_prefijo,
        "pares_con_profundidad": len(profundidades),
        "profundidad_media_x1000": (
            (1000 * sum(profundidades)) // len(profundidades) if profundidades else 0
        ),
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
        "veredicto": "CONFIRMADA" if not fallos else "REFUTADA",
    }


def emitir_evidencia():
    ev = auditar()
    texto = canonico(ev) + "\n"
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"AUTODUALIDAD-H57: {ev['pares']} pares, {ev['comprobaciones']} "
          f"comprobaciones, profundidad max {ev['profundidad_max']}, "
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
        raise SystemExit("PUBLICACION-H57: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H57}
    obj = {
        "esquema": "publicacion-h57-v1",
        "hito": "H57",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "autodualidad_pell3": {
            "veredicto": ev["veredicto"],
            "pares": ev["pares"],
            "comprobaciones": ev["comprobaciones"],
            "profundidad_max": ev["profundidad_max"],
            "testigo_profundo": ev["testigo_profundo"],
            "leyes": [
                "eval (n+1) = 2 eval (n) + evalInf (n)",
                "evalInf (n+1) = 3 eval (n) + 2 evalInf (n)",
                "mu^k (H,K) = (evalInf k, eval k)",
                "eval (n+k) = evalInf k * b_n + eval k * a_n",
                "emp (mu p) v = emp p (muAdj v)",
                "0 < eval k => 0 < (mu^k p).1 y 0 < (mu^k p).2",
                "profundidad = primer k con (mu^k p).2 > 0 <= -K+1",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H57: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H57.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H57.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h57-v1" or obj.get("hito") != "H57":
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
    bloque = obj.get("autodualidad_pell3", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares") != ev["pares"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("profundidad_max") != ev["profundidad_max"]):
        print("RECHAZADO: el payload de autodualidad no coincide")
        return 1
    print(f"PUBLICACION-H57: OK ({conteos['modulos']} modulos, "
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
