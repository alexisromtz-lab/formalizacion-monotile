#!/usr/bin/env python3
"""H80b: el defecto de Helly corregido y la torsion de `H_1` del complejo de conectores.

  python3 -B scripts/helly_torsion_h80.py --emitir
  python3 -B scripts/helly_torsion_h80.py --verificar

El defecto que se mide
----------------------
H77 midio el nervio de la familia `{C_r}`, con `C_r = {p : r | m_p}`.  Por el
lema del nervio, `X = union_r Delta(C_r)` tiene el tipo homotopico del nervio:
eso es exactamente lo que H77 midio.  Por tanto la cantidad

    b1(X) - b1(nervio)

es identicamente CERO por construccion; el `b1(X) - b1(Flag)` del plan
original solo mide algo si `Flag` es OTRO complejo.  Lo es: el complejo de
bandera del grafo de colisiones (primos `p, q` adyacentes si
`gcd(m_p, m_q) > 1`).  `X` es subcomplejo de `Flag`, con los mismos vertices y
las mismas aristas, pero `X` solo llena el triangulo `{i,j,k}` cuando existe un
primo `r` que divide a los tres `m_p` a la vez (`gcd(m_i,m_j,m_k) > 1`),
mientras `Flag` lo llena siempre que los tres pares colisionen.

La familia `{C_r}` tiene la propiedad de Helly si y solo si `X = Flag`.  El
defecto

    delta_helly = b1(X) - b1(Flag)  >= 0

mide cuanta homologia de grado 1 nace de triangulos que el test por pares
acepta y el test simultaneo rechaza.  Se mide que `delta_helly` es casi todo
`b1(X)`: el flag es casi rigido en grado 1 mientras el nervio crece.

Torsion
-------
`H_1(X; Z) = Z^b + T`.  Para un 2-complejo, `T` es la parte de torsion de
`coker(d_2)`, luego `T = (+)_i Z/d_i` con `d_i > 1` los invariantes de Smith
de `d_2` (`ker d_1` es sumando directo de `Z^E` porque `d_1` es suprayectiva).

Dos metodos, con alcances distintos y explicitos:

* SNF EXACTA sobre `Z` en los cortes chicos: da la torsion completa (todos los
  `d_i`), no solo la deteccion por primos;
* DETECCION modulo `l` en cortes mayores: `# {i : l | d_i} = r_Q - r_l`, con
  `r_Q` el rango sobre `Q` y `r_l` el rango sobre `F_l`.  Para `l = 2` sale
  gratis de los rangos sobre `F_2` ya calculados (`b1(F_2) > b1(Q)` es
  exactamente 2-torsion).

Correccion respecto del plan
----------------------------
El plan decia "rango modulo `l^k` con pivoteo en unidades para ver
multiplicidades".  Eso no funciona: el mayor menor que es unidad modulo `l^k`
es el mismo que modulo `l` (un entero es unidad mod `l^k` si y solo si no es
divisible por `l`), asi que `r_{l^k} = r_l` para todo `k` y la multiplicidad
no se ve.  Por eso la multiplicidad solo se obtiene con SNF exacta, y la
deteccion modular se limita a `k = 1`.

Lo que NO se prueba
-------------------
No se prueba que `H_1(X)` sea libre para todo primo: se prueba EXACTO en los
cortes con SNF (todos los `d_i = 1`) y se comprueba que ningun `l <= 31`
detecta torsion en los cortes medianos.  Nada de esto es teorema del kernel:
`X` no esta formalizado en Lean.  `b1(Flag)` se reduce solo sobre `F_2` con
bitsets, porque sobre `F_l` impar el flag tiene demasiados triangulos.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "helly-torsion-h80-v1"
EVIDENCIA = "EVIDENCIA_HELLY_TORSION_H80.json"
NERVIO_H77 = "EVIDENCIA_DESCENSO_NERVIO_H77.json"

# Cortes donde se comparan los dos complejos (todo sobre F_2, bitsets).
CORTES = (100, 200, 300, 500, 1000, 2000)
# Cortes con SNF exacta sobre Z (torsion completa).
CORTES_SNF = (100, 200, 300)
# Cortes donde se busca torsion impar modulo l (l <= 31).
CORTES_MOD = (100, 200, 300, 500)
PRIMOS_IMPARES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
PRIMOS_GRANDES = (1000000007, 1000000009)


# --- 1. Aritmetica exacta ---------------------------------------------


def criba(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def divisores(n, spf):
    ds = [1]
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def fib_mod(k, m):
    a, b = 0, 1
    for bit in bin(k)[2:]:
        c = a * ((2 * b - a) % m) % m
        d = (a * a + b * b) % m
        if bit == "1":
            a, b = d, (c + d) % m
        else:
            a, b = c, d
    return a


def zeta_div(p, spf):
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    return min(d for n in (p - 1, p + 1) for d in divisores(n, spf)
               if fib_mod(d, p) == 0)


def preparar(pmax):
    spf = criba(pmax + 1)
    primos = [p for p in range(2, pmax + 1) if spf[p] == p]
    zs = {p: zeta_div(p, spf) for p in primos}
    alfa = {p: zs[p] // math.gcd(zs[p], 2) for p in primos}
    m = {p: p * alfa[p] // math.gcd(p, alfa[p]) for p in primos}
    return primos, zs, m


def par(fraccion):
    return [fraccion.numerator, fraccion.denominator]


# --- 2. Grafos y complejos --------------------------------------------


def grafo(ps, m):
    v = len(ps)
    adj = [0] * v
    for i in range(v):
        mi = m[ps[i]]
        for j in range(i + 1, v):
            if math.gcd(mi, m[ps[j]]) > 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    aristas = {}
    for i in range(v):
        x = adj[i] & ~((1 << (i + 1)) - 1)
        while x:
            j = (x & -x).bit_length() - 1
            x ^= 1 << j
            aristas[(i, j)] = len(aristas)
    return adj, aristas


def triangulos(adj, ps, m, solo_conectores):
    """Genera los triangulos `i < j < k`, filtrando por el test simultaneo."""
    v = len(adj)
    for i in range(v):
        ai = adj[i] & ~((1 << (i + 1)) - 1)
        x = ai
        while x:
            j = (x & -x).bit_length() - 1
            x ^= 1 << j
            c = adj[j] & ai & ~((1 << (j + 1)) - 1)
            while c:
                k = (c & -c).bit_length() - 1
                c ^= 1 << k
                if solo_conectores:
                    if math.gcd(math.gcd(m[ps[i]], m[ps[j]]),
                                m[ps[k]]) == 1:
                        continue
                yield (i, j, k)


def cuentas(adj, ps, m):
    """Cuenta triangulos del flag y de X sin guardarlos."""
    flag = x = 0
    for _ in triangulos(adj, ps, m, False):
        flag += 1
    for _ in triangulos(adj, ps, m, True):
        x += 1
    return flag, x


def columna_f2(tri, aristas):
    i, j, k = tri
    return ((1 << aristas[(i, j)]) | (1 << aristas[(i, k)])
            | (1 << aristas[(j, k)]))


def columna_entera(tri, aristas):
    i, j, k = tri
    return {aristas[(i, j)]: 1, aristas[(i, k)]: -1, aristas[(j, k)]: 1}


def rango_gf2(columnas):
    base = {}
    for v in columnas:
        while v:
            b = v.bit_length() - 1
            if b in base:
                v ^= base[b]
            else:
                base[b] = v
                break
    return len(base)


def rango_mod(columnas, mod):
    """Rango sobre `F_mod` (mod primo), con pivoteo sobre la fila minima.

    Con `mod` primo todo coeficiente no nulo es unidad, asi que el pivoteo
    puede ser el clasico: la fila de indice minimo con coeficiente no nulo.
    Elegir la fila minima (en vez de escanear buscando una unidad) no cambia
    el rango y hace que la eliminacion sea estrictamente creciente en esa
    fila, luego termina y no rescandea el diccionario.
    """
    pivotes = {}
    for col in columnas:
        v = {r: c % mod for r, c in col.items() if c % mod}
        while v:
            fila = min(v)
            f = v[fila]
            base = pivotes.get(fila)
            if base is None:
                inv = pow(f, -1, mod)
                pivotes[fila] = {r: (c * inv) % mod for r, c in v.items()}
                break
            for r, c in base.items():
                nuevo = (v.get(r, 0) - f * c) % mod
                if nuevo:
                    v[r] = nuevo
                else:
                    v.pop(r, None)
    return len(pivotes)


def rango_racional(columnas):
    """Rango sobre Q via dos primos grandes; exige coincidencia.

    Las columnas entran con sus coeficientes enteros sin reducir (1 y -1):
    `rango_mod` los reduce el mismo, con el mismo primo que va a usar.  Reducir
    antes con otro primo dejaria coeficientes ajenos al cuerpo y el rango seria
    el de otra matriz; por eso se exige la coincidencia de los dos primos.
    """
    r1 = rango_mod(columnas, PRIMOS_GRANDES[0])
    r2 = rango_mod(columnas, PRIMOS_GRANDES[1])
    if r1 != r2:
        raise SystemExit("rango racional inestable entre dos primos grandes")
    return r1


# --- 3. Forma normal de Smith exacta (solo cortes chicos) -------------


def snf_diagonal(columnas, filas):
    """Invariantes de Smith de una matriz entera dada por columnas densas."""
    A = [[0] * len(columnas) for _ in range(filas)]
    for j, col in enumerate(columnas):
        for r, c in col.items():
            A[r][j] = c
    m, n = filas, len(columnas)
    diag = []
    t = 0
    while t < min(m, n):
        piv = None
        for i in range(t, m):
            for j in range(t, n):
                if A[i][j]:
                    piv = (i, j)
                    break
            if piv:
                break
        if piv is None:
            break
        pi, pj = piv
        if pi != t:
            A[t], A[pi] = A[pi], A[t]
        if pj != t:
            for r in range(m):
                A[r][t], A[r][pj] = A[r][pj], A[r][t]
        while True:
            limpio = True
            for i in range(t + 1, m):
                if A[i][t]:
                    q = A[i][t] // A[t][t]
                    if q:
                        for j in range(t, n):
                            A[i][j] -= q * A[t][j]
                    if A[i][t]:
                        A[t], A[i] = A[i], A[t]
                        limpio = False
                        break
            if not limpio:
                continue
            for j in range(t + 1, n):
                if A[t][j]:
                    q = A[t][j] // A[t][t]
                    if q:
                        for i in range(t, m):
                            A[i][j] -= q * A[i][t]
                    if A[t][j]:
                        for r in range(m):
                            A[r][t], A[r][j] = A[r][j], A[r][t]
                        limpio = False
                        break
            if limpio:
                break
        diag.append(abs(A[t][t]))
        t += 1
    # cadena de divisibilidad d_i | d_{i+1}
    for i in range(len(diag) - 1):
        a, b = diag[i], diag[i + 1]
        g = math.gcd(abs(a), abs(b))
        if g and abs(a) != g:
            diag[i], diag[i + 1] = g, (abs(a) // g) * abs(b)
    return diag


# --- 4. Auditor -------------------------------------------------------


class Auditor:
    def __init__(self):
        self.comprobaciones = 0
        self.fallas = []

    def exigir(self, cond, etiqueta, *detalle):
        self.comprobaciones += 1
        if not cond and len(self.fallas) < 60:
            self.fallas.append([etiqueta, *detalle])


def betti_nervio_h77():
    with open(NERVIO_H77, encoding="utf-8") as fh:
        d = json.load(fh)
    return {c["P"]: c["betti"][1] for c in d["homologia"]["cortes"]}


def complejo(ps, m):
    adj, aristas = grafo(ps, m)
    return adj, aristas, len(ps), len(aristas)


# --- 5. Medicion ------------------------------------------------------


def auditar(progreso=False):
    aud = Auditor()

    def paso(msg):
        if progreso:
            print(f"  ... {msg}", flush=True)

    nervio = betti_nervio_h77()
    pmax = max(CORTES)
    primos, zs, m = preparar(pmax)
    paso(f"preparar({pmax}): {len(primos)} primos")

    cortes = {}
    for corte in CORTES:
        ps = [p for p in primos if p <= corte]
        adj, aristas, v, e = complejo(ps, m)
        tf, tx = cuentas(adj, ps, m)
        gen_flag = (columna_f2(t, aristas)
                    for t in triangulos(adj, ps, m, False))
        r2_flag = rango_gf2(gen_flag)
        gen_x = (columna_f2(t, aristas)
                 for t in triangulos(adj, ps, m, True))
        r2_x = rango_gf2(gen_x)
        paso(f"P={corte}: V={v} E={e} tri={tf}/{tx} rango2={r2_flag}/{r2_x}")
        b1_flag = e - v + 1 - r2_flag
        b1_x = e - v + 1 - r2_x
        delta = b1_x - b1_flag
        fila = {
            "P": corte, "V": v, "E": e,
            "triangulos_flag": tf, "triangulos_X": tx,
            "no_helly": tf - tx,
            "fraccion_no_helly": par(Fraction(tf - tx, tf)),
            "rango2_d2_flag": r2_flag, "rango2_d2_X": r2_x,
            "b1_flag": b1_flag, "b1_X": b1_x,
            "delta_helly": delta,
            "delta_sobre_b1X": par(Fraction(delta, b1_x)),
        }
        if corte in nervio:
            fila["b1_nervio_h77"] = nervio[corte]
            aud.exigir(nervio[corte] == b1_x, "nervio_h77", corte,
                       nervio[corte], b1_x)
        aud.exigir(delta >= 0, "delta_positivo", corte, delta)
        aud.exigir(tx <= tf, "X_sub_flag", corte, tx, tf)
        aud.exigir(b1_flag <= b1_x, "flag_rigido", corte, b1_flag, b1_x)
        cortes[str(corte)] = fila

    # SNF exacta en los cortes chicos.
    snf = {}
    for corte in CORTES_SNF:
        ps = [p for p in primos if p <= corte]
        adj, aristas, v, e = complejo(ps, m)
        cols = [columna_entera(t, aristas)
                for t in triangulos(adj, ps, m, True)]
        diag = snf_diagonal(cols, e)
        r = sum(1 for d in diag if d)
        b1 = e - v + 1 - r
        torsion = [d for d in diag if d != 1]
        snf[str(corte)] = {
            "P": corte, "E": e, "rango": r,
            "invariantes": diag[:8],
            "invariantes_distintos_de_1": torsion[:8],
            "n_invariantes": r,
            "n_no_triviales": len(torsion),
            "b1": b1,
            "b1_F2": cortes[str(corte)]["b1_X"],
        }
        aud.exigir(b1 == cortes[str(corte)]["b1_X"], "snf_coherente", corte,
                   b1, cortes[str(corte)]["b1_X"])
        aud.exigir(not torsion, "snf_sin_torsion", corte, torsion[:4])
        paso(f"P={corte}: SNF rango={r} b1={b1} "
             f"no_triviales={len(torsion)}")

    # Deteccion de torsion impar; el 2 sale de los rangos sobre F_2.
    deteccion = {}
    for corte in CORTES_MOD:
        ps = [p for p in primos if p <= corte]
        adj, aristas, v, e = complejo(ps, m)
        tris = list(triangulos(adj, ps, m, True))
        cols = [columna_entera(t, aristas) for t in tris]
        r_q = rango_racional(cols)
        b1_q = e - v + 1 - r_q
        filas = {}
        for ell in PRIMOS_IMPARES:
            r_l = rango_mod(cols, ell)
            filas[str(ell)] = {"rango": r_l, "divisibles": r_q - r_l}
            aud.exigir(r_l <= r_q, "rango_mod_racional", corte, ell, r_l, r_q)
        paso(f"P={corte}: torsion, rango_Q={r_q} b1_Q={b1_q} "
             f"(2: b1_F2={cortes[str(corte)]['b1_X']})")
        b1_f2 = cortes[str(corte)]["b1_X"]
        deteccion[str(corte)] = {
            "P": corte, "b1_Q": b1_q, "b1_F2": b1_f2,
            "torsion_2": b1_f2 > b1_q,
            "por_primo_impar": filas,
            "primos_sin_torsion": sorted(
                int(ell) for ell, d in filas.items() if d["divisibles"] == 0),
        }
        aud.exigir(b1_q == cortes[str(corte)]["b1_X"], "rango_Q_coherente",
                   corte, b1_q, cortes[str(corte)]["b1_X"])
        aud.exigir(not deteccion[str(corte)]["torsion_2"], "torsion_2", corte)
        aud.exigir(all(d["divisibles"] == 0 for d in filas.values()),
                   "torsion_impar", corte,
                   {k: v for k, v in filas.items() if v["divisibles"]})

    veredicto = "CONFIRMADA" if not aud.fallas else "REFUTADA"
    return {
        "esquema": ESQUEMA,
        "hito": "H80",
        "veredicto": veredicto,
        "comprobaciones": aud.comprobaciones,
        "fallos": {"total": len(aud.fallas), "primeros": aud.fallas},
        "definicion": ("delta_helly = b1(X) - b1(Flag); X = union_r "
                       "Delta(C_r) es subcomplejo de Flag, mismos vertices "
                       "y aristas, y solo llena el triangulo {i,j,k} cuando "
                       "gcd(m_i,m_j,m_k) > 1"),
        "correccion": ("b1(X) - b1(nervio) es cero por el lema del nervio; "
                       "el defecto con contenido compara X con el complejo "
                       "de bandera del grafo de colisiones"),
        "correccion_torsion": ("el rango con pivoteo en unidades modulo "
                               "l^k coincide con el de modulo l: las "
                               "multiplicidades exigen SNF exacta"),
        "cortes": cortes,
        "snf": snf,
        "deteccion": deteccion,
        "lectura": ("el test por pares llena casi todos los ciclos "
                    "(b1(Flag) <= 3 en el rango medido); el test simultaneo "
                    "deja b1(X) ciclos independientes, asi que casi toda la "
                    "homologia del nervio es no-Helly"),
        "alcances": [
            "m_p = lcm(p, z(p)/gcd(z(p),2)), la misma construccion de "
            "H76/H77/H79",
            "b1(X) reproduce b1(nervio) de H77 en los cortes 1000 y 2000, "
            "que es el lema del nervio comprobado a mano",
            "SNF exacta sobre Z solo en P = " + ", ".join(
                str(c) for c in CORTES_SNF) + ": alli la torsion es "
            "completa (no solo la deteccion por primos)",
            "deteccion impar solo para l in " + str(list(PRIMOS_IMPARES))
            + " y P <= " + str(max(CORTES_MOD))
            + "; no se afirma ausencia de torsion con primos mayores",
            "b1(Flag) se reduce sobre F_2 con bitsets; sobre F_l impar el "
            "flag tiene demasiados triangulos",
            "sin floats, sin aleatoriedad: gcd y Fraction enteros",
        ],
    }


# --- 6. Emision y verificacion ----------------------------------------


def canonico(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"))


def sha256_archivo(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for bloque in iter(lambda: fh.read(65536), b""):
            h.update(bloque)
    return h.hexdigest()


def emitir_evidencia():
    ev = auditar(progreso=True)
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(canonico(ev) + "\n")
    print(f"HELLY-TORSION-H80: {ev['veredicto']} "
          f"({ev['comprobaciones']} comprobaciones, "
          f"{ev['fallos']['total']} fallos)")
    for k in sorted(ev["cortes"], key=int):
        c = ev["cortes"][k]
        print(f"  P={c['P']:6d} V={c['V']:5d} E={c['E']:6d} "
              f"triFlag={c['triangulos_flag']:7d} triX={c['triangulos_X']:7d} "
              f"b1Flag={c['b1_flag']:3d} b1X={c['b1_X']:4d} "
              f"delta={c['delta_helly']:4d} "
              f"noHelly={c['fraccion_no_helly'][0]}/{c['fraccion_no_helly'][1]}")
    for k in sorted(ev["snf"], key=int):
        s = ev["snf"][k]
        print(f"  SNF P={s['P']}: rango={s['rango']} b1={s['b1']} "
              f"no_triviales={s['n_no_triviales']}")
    for k in sorted(ev["deteccion"], key=int):
        d = ev["deteccion"][k]
        print(f"  deteccion P={d['P']}: b1_Q={d['b1_Q']} b1_F2={d['b1_F2']} "
              f"torsion2={d['torsion_2']} sin_torsion_impar="
              f"{d['primos_sin_torsion']}")
    return 0


def verificar():
    try:
        with open(EVIDENCIA, encoding="utf-8") as fh:
            guardado = json.load(fh)
    except OSError:
        print("RECHAZADO: falta la evidencia; corre --emitir")
        return 1
    actual = auditar()
    if canonico(guardado) != canonico(actual):
        print("RECHAZADO: la evidencia no coincide con la reaplicacion")
        for k in actual:
            if guardado.get(k) != actual[k]:
                print(f"  difiere: {k}")
        return 1
    if actual["fallos"]["total"]:
        print(f"REFUTADA: {actual['fallos']}")
        return 1
    print(f"HELLY-TORSION-H80: OK ({actual['comprobaciones']} "
          f"comprobaciones, 0 fallos)")
    return 0


def main(argv):
    if "--verificar" in argv:
        return verificar()
    if "--emitir" in argv:
        return emitir_evidencia()
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
