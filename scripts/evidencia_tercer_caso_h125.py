#!/usr/bin/env python3
"""Oraculo sellado del tercer caso (H125).

  python3 -B scripts/evidencia_tercer_caso_h125.py --verificar
  python3 -B scripts/evidencia_tercer_caso_h125.py --sellar

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys`.

Recalcula desde cero, con aritmetica exacta, la clasificacion del tercer caso
de H111/H113/H122 y la **sella** como evidencia reproducible: cualquiera puede
romperla sin instalar Lean.

## La ley (H123)

Escribiendo `m = 2^k n` con `n` impar, `a = a(m)` el rango de aparicion
(`m | F_(2j) <=> a | j`), `a_q = a(q)` para cada potencia de primo impar
`q = p^e || n`, y

    eps_q = (-1)  si  c_q = F_(2 a_q - 1) = -1 (mod q),   +1  si no,
    sigma_q = eps_q ^ (a / a_q),

entonces `m` es tercer caso (`c_m^2 = 1`, `c_m != +-1 (mod m)`) si y solo si:

  * `k <= 1`: los `sigma_q` no son todos iguales;
  * `k = 2`  : algun `sigma_q = -1`;
  * `k >= 3` : `a / a(2^k)` es impar, o algun `sigma_q = -1`.

Dos trampas que la ley respeta y que un enunciado ingenuo no ve:

  1. El bloque `2` no distingue `+1` de `-1` (`1 = -1 mod 2`): **no cuenta**
     como bloque.  Por eso `6` no es tercer caso aunque `c_3 = -1`.
  2. El signo que ve un bloque es **su potencia** `eps_q^(a/a_q)`, no su
     escalar local.  Por eso `15` si es tercer caso: `3` ve `-1` (exponente
     `5`) y `5` ve `+1` (exponente `2`).

## Lo que se comprueba (0 discrepancias exigidas)

  * `rango`: `m | F_(2j) <=> a | j` para `j = 1 .. min(4a, 400)`.
  * `cassini`: `c_m^2 = 1 (mod m)` para todo `m` (H109).
  * `clasificacion`: la tabla de arriba contra el calculo directo, todo
    `m <= MAX`, con el motivo del tercer caso cuando lo es.
  * `dos_bloques` (H123a): para `u, v` coprimos, `3 <= u, v`,
    `c_u, c_v in +-1` y `u v <= MAX`:

        (u v no ve +-1)  <=>  sigma_u != sigma_v.

  * `testigos`: `15`, `21`, `24` y `45` con su escalar, sus signos y su
    clasificacion; `45` es el control uniforme (dos bloques con `-1` local,
    ambos `+1` tras elevar).

## Convenio de sello

El JSON es canonico (`sort_keys`, separadores `,` `:`) y lleva un `sha256`
calculado sobre el objeto sin ese campo.  `--verificar` recalcula desde cero y
exige igualdad byte a byte; `--sellar` escribe el archivo.
"""
import hashlib
import json
import sys

ESQUEMA = "tercer-caso-h125-v1"
EVIDENCIA = "EVIDENCIA_TERCER_CASO.json"
MAX = 10000
J_RANGO = 400          # testigos del rango de aparicion por modulo
TESTIGOS = (15, 21, 24, 45)


# --- Aritmetica exacta --------------------------------------------------

def criba(n):
    es = bytearray([1]) * (n + 1)
    es[0] = es[1] = 0
    i = 2
    while i * i <= n:
        if es[i]:
            es[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
        i += 1
    return [i for i in range(n + 1) if es[i]]


def menor_factor(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def factores(n, spf):
    out = []
    while n > 1:
        q = spf[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        out.append((q, e))
    return out


def fib_mod(n, mod):
    """`(F_n, F_(n+1)) mod mod` por doblado; solo enteros."""
    if n == 0:
        return (0, 1)
    x, y = fib_mod(n >> 1, mod)
    c = (x * ((2 * y - x) % mod)) % mod
    d = (x * x + y * y) % mod
    if n & 1:
        return (d, (c + d) % mod)
    return (c, d)


def fib(n, mod):
    return fib_mod(n, mod)[0]


def alpha_clasico(m):
    """`min k >= 1` con `m | F_k`; se usa solo sobre potencias de primo."""
    a, b = 0, 1
    k = 0
    while True:
        k += 1
        a, b = b, (a + b) % m
        if a % m == 0:
            return k


def lcm(a, b):
    from math import gcd
    return a // gcd(a, b) * b


def tabla_alpha(spf, tope):
    """`alpha(m)` por bloques: `lcm` de los `alpha(p^e)`."""
    alpha_pp = {}
    for q in criba(tope):
        p = q
        while p <= tope:
            alpha_pp[p] = alpha_clasico(p)
            p *= q
    alpha = [1] * (tope + 1)
    for m in range(2, tope + 1):
        out = 1
        for q, e in factores(m, spf):
            out = lcm(out, alpha_pp[q ** e])
        alpha[m] = out
    return alpha


def rango(alpha_m):
    """`a(m)`: H121 da `alpha in {a, 2a}`; para `m >= 3`, `a = alpha/2` si
    `alpha` es par."""
    return alpha_m // 2 if alpha_m % 2 == 0 else alpha_m


def escalar(m, a):
    return fib(2 * a - 1, m)


def tercer_caso(m, a):
    c = escalar(m, a)
    return c * c % m == 1 and c not in (1, m - 1)


# --- La ley de H123 -----------------------------------------------------

def bloques_impares(n, spf):
    return [q ** e for q, e in factores(n, spf) if q != 2]


def sigma(q, a, aq):
    """Signo que el bloque `q` ve dentro de `m` de rango `a`."""
    if escalar(q, aq) % q != q - 1:
        return 1
    return -1 if (a // aq) % 2 == 1 else 1


def predecir(m, alpha, spf):
    a = rango(alpha[m])
    n, k = m, 0
    while n % 2 == 0:
        n //= 2
        k += 1
    signos = [sigma(q, a, rango(alpha[q])) for q in bloques_impares(n, spf)]
    if k >= 3:
        a2 = rango(alpha[2 ** k])
        torre = (a // a2) % 2 == 1
        return torre or (-1 in signos), ("torre" if torre else
                                        "signo" if -1 in signos else "uniforme")
    if k == 2:
        return (-1 in signos), ("signo" if -1 in signos else "uniforme")
    return len(set(signos)) > 1, ("mixto" if len(set(signos)) > 1
                                  else "uniforme")


# --- Recoleccion --------------------------------------------------------

def auditar():
    spf = menor_factor(MAX)
    alpha = tabla_alpha(spf, MAX)
    fallos = []

    # 1. rango: m | F_(2j) <=> a | j
    rango_ok = 0
    for m in range(3, MAX + 1):
        a = rango(alpha[m])
        for j in range(1, min(4 * a, J_RANGO) + 1):
            if (fib(2 * j, m) == 0) != (j % a == 0):
                fallos.append(["rango", m, a, j])
                break
        else:
            rango_ok += 1

    # 2. Cassini/escalar involutivo: c^2 = 1 (mod m)
    cassini_ok = 0
    for m in range(3, MAX + 1):
        a = rango(alpha[m])
        c = escalar(m, a)
        if c * c % m != 1:
            fallos.append(["cassini", m, a, c])
        else:
            cassini_ok += 1

    # 3. clasificacion de H123 y motivos
    motivos = {"uniforme": 0, "signo": 0, "mixto": 0, "torre": 0}
    terceros = 0
    clasificacion_ok = 0
    por_k = {str(k): {"total": 0, "tercero": 0, "torre_impar": 0}
             for k in range(0, 15)}
    for m in range(3, MAX + 1):
        a = rango(alpha[m])
        real = tercer_caso(m, a)
        pred, motivo = predecir(m, alpha, spf)
        if real != pred:
            fallos.append(["clasificacion", m, a, real, pred, motivo])
        else:
            clasificacion_ok += 1
        if real:
            terceros += 1
            motivos[motivo] += 1
        n, k = m, 0
        while n % 2 == 0:
            n //= 2
            k += 1
        fila = por_k.setdefault(str(k), {"total": 0, "tercero": 0,
                                         "torre_impar": 0})
        fila["total"] += 1
        if real:
            fila["tercero"] += 1
        if motivo == "torre":
            fila["torre_impar"] += 1

    # 4. la ley de dos bloques (H123a), con bloques de signo local +-1
    dos_ok = 0
    dos_total = 0
    dos_fallos = []
    for u in range(3, MAX // 3 + 1):
        au = rango(alpha[u])
        if escalar(u, au) not in (1, u - 1):
            continue
        for v in range(u + 1, MAX // u + 1):
            if u * v > MAX:
                break
            from math import gcd
            if gcd(u, v) != 1:
                continue
            av = rango(alpha[v])
            if escalar(v, av) not in (1, v - 1):
                continue
            a = rango(alpha[u * v])
            real = tercer_caso(u * v, a)
            pred = sigma(u, a, au) != sigma(v, a, av)
            dos_total += 1
            if real == pred:
                dos_ok += 1
            elif len(dos_fallos) < 8:
                dos_fallos.append([u, v, u * v, real, pred])
    if dos_fallos:
        fallos.extend(["dos_bloques", *f] for f in dos_fallos)

    # 5. testigos
    testigos = []
    for m in TESTIGOS:
        a = rango(alpha[m])
        c = escalar(m, a)
        n, k = m, 0
        while n % 2 == 0:
            n //= 2
            k += 1
        signos = {str(q): sigma(q, a, rango(alpha[q]))
                  for q in bloques_impares(n, spf)}
        real, motivo = predecir(m, alpha, spf)
        testigos.append({
            "m": m, "alpha": alpha[m], "a": a, "c": c, "tercero": real,
            "motivo": motivo, "k": k, "signos": signos,
            "c_mod_m_es_pm1": c in (1, m - 1),
        })

    densidad = [terceros, MAX - 2]
    return {
        "esquema": ESQUEMA,
        "MAX": MAX,
        "ley": [
            "m = 2^k n, n impar; a = a(m), eps_q^(a/a_q) el signo de cada bloque",
            "k <= 1: tercer caso <=> los signos no son todos iguales",
            "k = 2 : tercer caso <=> algun signo es -1",
            "k >= 3: tercer caso <=> a/a(2^k) impar o algun signo es -1",
            "H123a: u v no ve +-1 <=> sigma_u != sigma_v (u,v coprimos, >= 3)",
        ],
        "rango": {"comprobados": rango_ok, "j_max": J_RANGO},
        "cassini": {"comprobados": cassini_ok},
        "clasificacion": {"comprobados": clasificacion_ok,
                          "terceros": terceros, "motivos": motivos,
                          "por_k": por_k},
        "dos_bloques": {"pares": dos_total, "ok": dos_ok,
                        "primeros_fallos": dos_fallos},
        "testigos": testigos,
        "densidad_tercero": densidad,
        "comprobaciones": rango_ok + cassini_ok + clasificacion_ok + dos_total,
        "fallos": fallos,
        "primeros_fallos": fallos[:8],
        "veredicto": "CONFIRMADA" if not fallos else "REFUTADA",
    }


# --- Sello --------------------------------------------------------------

def canonico(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"))


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sellar_objeto(ev):
    obj = dict(ev)
    obj["sha256"] = sha256_texto(canonico(ev))
    return obj


def resumen(ev):
    cl = ev["clasificacion"]
    return (f"TERCER-CASO-H125: {ev['clasificacion']['comprobados']} "
            f"modulos <= {ev['MAX']}, tercer caso {cl['terceros']} "
            f"(motivos {cl['motivos']}), "
            f"dos_bloques {ev['dos_bloques']['ok']}/"
            f"{ev['dos_bloques']['pares']}, "
            f"{ev['comprobaciones']} comprobaciones, "
            f"fallos {len(ev['fallos'])}, veredicto {ev['veredicto']}")


def sellar():
    ev = auditar()
    obj = sellar_objeto(ev)
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(resumen(ev))
    print(f"sha256 {obj['sha256']}")
    if ev["fallos"]:
        print("fallos:", ev["primeros_fallos"])
    return 0 if ev["veredicto"] == "CONFIRMADA" else 1


def verificar():
    try:
        with open(EVIDENCIA, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print(f"RECHAZADO: falta {EVIDENCIA}")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del sello no coincide")
        return 1
    ev = auditar()
    if canonico(obj) != canonico(ev):
        print("RECHAZADO: el oraculo no reproduce la evidencia sellada")
        return 1
    if ev["veredicto"] != "CONFIRMADA":
        print(resumen(ev))
        print("RECHAZADO:", ev["primeros_fallos"])
        return 1
    print("TERCER-CASO-H125: INTACTO")
    print(resumen(ev))
    return 0


def main(argv):
    if "--sellar" in argv:
        return sellar()
    if "--verificar" in argv:
        return verificar()
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
