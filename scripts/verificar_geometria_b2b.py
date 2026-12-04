#!/usr/bin/env python3
"""Verificador B2B autonomo del recibo `RECIBO_B2B.json`.

  python3 -B scripts/verificar_geometria_b2b.py [ARCHIVO]
Sin imports internos y sin `float`: reproduce el anillo de 12 copias quirales del
Spectre de radio 5 con enteros de Z[zeta12], recalcula los 12 936 pares de aristas
y compara campo a campo contra el recibo; un byte cambiado devuelve RC 1.
"""
import hashlib
import json
import sys
from itertools import product

RADIO, BALDOSAS = 5, 12
SPECTRE = [
    (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
    (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
    (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
    (1, 0, 0, 1), (0, 0, 0, 1),
]
PARES_IJ = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
_C1, _C2 = {}, {}


def rot30(p):
    a, b, c, d = p
    return (-d, a, b + d, c)


def add(p, q):
    return tuple(x + y for x, y in zip(p, q))


def proj(p):
    return (p[0], p[2])


def proj2(p):
    return (p[1], p[3])


def caja(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return (min(xs), max(xs), min(ys), max(ys))


def disj_box(A, B):
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def caja1(e):
    if e not in _C1:
        _C1[e] = caja([proj(e[0]), proj(e[1])])
    return _C1[e]


def caja2(e):
    if e not in _C2:
        _C2[e] = caja([proj2(e[0]), proj2(e[1])])
    return _C2[e]


def disj(e1, e2):
    return disj_box(caja1(e1), caja1(e2))


def disj_either(e1, e2):
    return disj(e1, e2) or disj_box(caja2(e1), caja2(e2))


def on_seg_z(a, b, q):
    if not all(min(a[i], b[i]) <= q[i] <= max(a[i], b[i]) for i in range(4)):
        return False
    return all((q[i] - a[i]) * (b[j] - a[j]) == (q[j] - a[j]) * (b[i] - a[i])
               for i, j in PARES_IJ)


def puntos_caja(A, B):
    x0, x1 = max(A[0], B[0]), min(A[1], B[1])
    y0, y1 = max(A[2], B[2]), min(A[3], B[3])
    if x0 > x1 or y0 > y1:
        return []
    return list(product(range(x0, x1 + 1), range(y0, y1 + 1)))


def contacto(e1, e2):
    if disj_either(e1, e2):
        return False
    for (x, y), (u, v) in product(puntos_caja(caja1(e1), caja1(e2)),
                                  puntos_caja(caja2(e1), caja2(e2))):
        q = (x, u, y, v)
        if on_seg_z(e1[0], e1[1], q) and on_seg_z(e2[0], e2[1], q):
            return True
    return False


def baldosa(k):
    verts, t = SPECTRE, (RADIO, 0, 0, 0)
    for _ in range(k % 12):
        verts = [rot30(v) for v in verts]
        t = rot30(t)
    return [add(v, t) for v in verts]


def aristas(t):
    return [(t[i], t[(i + 1) % len(t)]) for i in range(len(t))]


def caso():
    ejes = [aristas(baldosa(k)) for k in range(BALDOSAS)]
    pares = poda1 = poda2 = contactos = 0
    for i in range(len(ejes)):
        for j in range(i + 1, len(ejes)):
            for e1 in ejes[i]:
                for e2 in ejes[j]:
                    pares += 1
                    if disj(e1, e2):
                        poda1 += 1
                    if disj_either(e1, e2):
                        poda2 += 1
                    elif contacto(e1, e2):
                        contactos += 1
    return {
        "aritmetica": "int exacto en Z[zeta12]; sin float; sin red",
        "baldosas": BALDOSAS,
        "caso": "anillo-spectre-z12-radio-5",
        "contactos": contactos,
        "esquema": "recibo-b2b-v1",
        "pares": pares,
        "poda": f"{poda2}/{pares}",
        "poda_den": pares,
        "poda_num": poda2,
        "poda_proj1": poda1,
        "poda_proj1_den": pares,
        "veredicto": "SIN_COLISION" if contactos == 0 else "COLISION",
    }


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def main(argv):
    ruta = argv[1] if len(argv) > 1 else "RECIBO_B2B.json"
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        print("RECHAZADO: el recibo debe ser una sola linea")
        return 1
    try:
        obj = json.loads(texto)
    except ValueError as e:
        print(f"RECHAZADO: JSON invalido ({e})")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None:
        print("RECHAZADO: falta sha256")
        return 1
    if sha != hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest():
        print("RECHAZADO: sha256 no coincide con el contenido")
        return 1
    esperado = caso()
    if set(obj) != set(esperado):
        print(f"RECHAZADO: campos distintos {sorted(set(obj) ^ set(esperado))}")
        return 1
    for k, v in esperado.items():
        if obj[k] != v:
            print(f"RECHAZADO: {k}: {obj[k]!r} != {v!r}")
            return 1
    print(f"RECIBO VALIDO: {obj['caso']} ({obj['pares']} pares, "
          f"poda {obj['poda']}, {obj['contactos']} contactos, "
          f"veredicto {obj['veredicto']})")
    print(f"sha256 {sha}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
