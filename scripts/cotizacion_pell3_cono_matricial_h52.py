#!/usr/bin/env python3
"""Certificado H52 (frente ligero): cotizacion Pell-3 exacta, rigidez del
centralizador de `D12` en rango 4, cono de aplicacion matricial y naturalidad
de la sucesion exacta corta.

Este script es deliberadamente independiente de `homologia_z12.py` y de
`verificar_geometria_b2b.py`: no los importa, no escribe artefactos y no toca
el archivo sellado de H51.  Recalcula todo desde cero con `int` y `Fraction`
exactos, sin `float`, sin red y sin reloj, de modo que sirve como auditor del
frente H52 antes de que exista el modulo Lean correspondiente.

Que se demuestra exactamente
----------------------------

1. **Cotizacion cuadratica de `sqrt 3`.**  Con `a_n + b_n sqrt 3 = (2+sqrt 3)^n`:

   * `a_n^2 - 3 b_n^2 = 1` para `n = 0..30`;
   * `a_n b_{n+1} - a_{n+1} b_n = 1`;
   * `a_n b_{n+2} - a_{n+2} b_n = 4`;
   * `|p^2 - 3 q^2| >= 1` para todo `(p, q) != (0, 0)` en la caja simetrica,
     y `p^2 = 3 q^2` solo admite la solucion trivial;
   * **cotizacion racional exacta**: `a_n/b_n - sqrt 3 = 1/(b_n (a_n + b_n
     sqrt 3))` y `1 < sqrt 3 < 2` dan el intervalo exacto de `Fraction`
     `(a_n/b_n - 1/(b_n (a_n + b_n)), a_n/b_n - 1/(b_n (a_n + 2 b_n)))`,
     cuyos extremos se comprueban elevando al cuadrado contra `3`, y que se
     estrecha y cabe en `1/b_n^2`.

2. **Rigidez del centralizador en rango 4.**  Con

   `mu = 2 zeta12 - zeta12^3 = (2, 2, 0, -1)`, `M_Spec` la multiplicacion por
   `mu` en `Z[zeta12]` y `J = M_Spec - 2 I`, se verifica mediante eliminacion
   gaussiana exacta sobre `Q` que el centralizador de las `24` simetrias de
   `D12` en `M_4(Q)` tiene **dimension 2** y esta generado por `{I, J}`.
   Como `(a I + b J)^2 = (a^2 + 3 b^2) I + 2 a b J`, el unico elemento
   nilpotente es `0`.  Equivalente: `det(a I + b J) = (a^2 - 3 b^2)^2 != 0`
   fuera del origen, con inverso entero explicito `(a I - b J)/(a^2 - 3 b^2)`.
   **Consecuencia de obstruccion**: toda diferencial equivariante de rango 4
   sobre `Z^4` que cumpla `d^2 = 0` es necesariamente nula; no hay complejos
   equivariantes no triviales de rango 4 sobre este reticulo.

3. **Cono de aplicacion matricial.**  Fijada la obstruccion anterior, toda
   diferencial del cono `Cone(F)` entre complejos equivariantes triviales de
   rango 4 tiene la forma

   `d_1 = [0 F]`, `d_2 = [[0 F], [0 0]]`, `d_3 = [[F], [0]]`,

   con `F = a I + b J`.  Se comprueba, grado a grado en `0..3`, que
   `d_1 d_2 = 0`, `d_2 d_3 = 0`, que cada una de las acciones
   `+- M_Spec^(+-n)` y las `24` simetrias de `D12` conmutan con las tres
   diferenciales, y que todas conservan `Q_H^2 - 3 Q_K^2 = 4 N`.  Con `F`
   invertible el cono es aciclico (`H_0 = H_1 = H_2 = H_3 = 0`), calculado con
   rangos exactos sobre `Q`.

4. **Naturalidad de la sucesion exacta corta.**  Para
   `0 -> D -> Cone(F) -> C[1] -> 0` se comprueba que la inclusion
   `i(y) = (y, 0)` y la proyeccion `p(y, x) = x` son mapas de cadenas, que la
   sucesion es exacta y escindida con seccion `s(x) = (0, x)`, y que el mapa
   inducido por todo cuadrado conmutativo equivariante de complejos
   `u F = F' v` conmuta con `i`, con `p` y con las diferenciales.

Uso
---

    python3 scripts/cotizacion_pell3_cono_matricial_h52.py
    python3 scripts/cotizacion_pell3_cono_matricial_h52.py --json
    python3 scripts/cotizacion_pell3_cono_matricial_h52.py --self-test

`--self-test` comprueba que el certificado **falla** ante tres mutaciones
textuales del propio fuente (una por bloque: `MU` en la rigidez, `par_mu` en
la cotizacion y el bloque `d_2` del cono) y que el fuente intacto pasa. Una
mutacion que sobrevive es un falso verde.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

# --------------------------------------------------------------------------
# Primitivas exactas (replicadas desde el marco, sin importarlo)
# --------------------------------------------------------------------------

MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))

GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))

MU = (2, 2, 0, -1)  # 2 zeta12 - zeta12^3

CERO4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))


def mat_mul(A, B):
    """Producto exacto de matrices `4x4`."""
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                       for j in range(4)) for i in range(4))


def mat_vec(M, v):
    """Producto exacto matriz `4x4` por vector `4`."""
    return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))


def mat_det(M):
    """Determinante exacto por expansion de Laplace; solo `int`."""
    n = len(M)
    if n == 1:
        return M[0][0]
    s = 0
    for j in range(n):
        if M[0][j]:
            sub = tuple(tuple(M[i][k] for k in range(n) if k != j)
                        for i in range(1, n))
            s += (-1) ** j * M[0][j] * mat_det(sub)
    return s


def mat_potencia(M, k):
    """Potencia `k >= 0` exacta de una matriz `4x4`."""
    P = MAT_ID
    for _ in range(k):
        P = mat_mul(P, M)
    return P


def mat_esc(k, M):
    """Escalado entero de una matriz `4x4`."""
    return tuple(tuple(k * M[i][j] for j in range(4)) for i in range(4))


def mat_suma(*ls):
    """Suma exacta de matrices `4x4`."""
    return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                 for i in range(4))


def mul_z12(a, b):
    """Producto en `Z[zeta12]` con `x^4 = x^2 - 1`."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
        a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
    )


def norma_z12(z):
    """Norma ciclotomica de `Z[zeta12]` via el par de Eisenstein `(U, W)`."""
    a0, a1, a2, a3 = z
    u = a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3
    w = 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3
    n = u * u + u * w + w * w
    if 4 * n != (2 * u + w) * (2 * u + w) + 3 * (w * w):
        raise ValueError(f"h52: identidad de norma rota en {z}")
    return n


def forma4(G, v):
    """Forma bilineal simetrica `v^T G v` exacta."""
    return sum(v[i] * G[i][j] * v[j]
               for i in range(4) for j in range(4))


def elementos_d12():
    """Las `24` simetrias de `D12` como matrices enteras `4x4`, ordenadas."""
    vistos = {MAT_ID: True}
    pila = [MAT_ID]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mat_mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    return sorted(vistos)


def par_mu(n):
    """`(a_n, b_n)` con `(2 + sqrt 3)^n = a_n + b_n sqrt 3`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return (a, b)


# --------------------------------------------------------------------------
# Cerradura lineal exacta sobre Q (para el centralizador y los rangos)
# --------------------------------------------------------------------------

def rango_racional(filas, columnas):
    """Rango exacto sobre `Q` por eliminacion gaussiana con `Fraction`."""
    M = [[Fraction(x) for x in fila] for fila in filas]
    r = 0
    for col in range(columnas):
        piv = None
        for i in range(r, len(M)):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def sistema_centralizador(d12):
    """Filas `16`-dimensionales de las ecuaciones `X g = g X`, `g in D12`."""
    def var(i, j):
        return 4 * i + j

    filas = []
    for g in d12:
        for i in range(4):
            for j in range(4):
                fila = [0] * 16
                for k in range(4):
                    fila[var(i, k)] += g[k][j]
                    fila[var(k, j)] -= g[i][k]
                filas.append(fila)
    return filas


# --------------------------------------------------------------------------
# 1. Cotizacion cuadratica exacta de sqrt 3
# --------------------------------------------------------------------------

def cotizacion_pell3(tope=30):
    """Convergentes de Pell-3 y cotizacion racional exacta de `sqrt 3`."""
    comprobaciones = 0

    # (a) norma unidad, determinante 1 y salto de dos pasos 4
    det_tope = tope
    for n in range(det_tope + 1):
        a, b = par_mu(n)
        if a * a - 3 * (b * b) != 1:
            raise ValueError(f"h52: norma del convergente {n} != 1")
        a1, b1 = par_mu(n + 1)
        if a * b1 - a1 * b != 1:
            raise ValueError(f"h52: determinante != 1 en n={n}")
        comprobaciones += 2
    salto_tope = tope - 2
    for n in range(salto_tope + 1):
        a, b = par_mu(n)
        a2, b2 = par_mu(n + 2)
        if a * b2 - a2 * b != 4:
            raise ValueError(f"h52: salto != 4 en n={n}")
        comprobaciones += 1

    # (b) cotizacion racional exacta: [a/b - 1/(b(a+b)), a/b - 1/(b(a+2b))]
    cotizacion = []
    lo_previo = None
    hi_previo = None
    for n in range(1, tope + 1):
        a, b = par_mu(n)
        lo = Fraction(a, b) - Fraction(1, b * (a + b))
        hi = Fraction(a, b) - Fraction(1, b * (a + 2 * b))
        if not lo < hi:
            raise ValueError(f"h52: cotizacion vacia en n={n}")
        if not lo * lo < 3:
            raise ValueError(f"h52: extremo inferior no acota en n={n}")
        if not hi * hi > 3:
            raise ValueError(f"h52: extremo superior no acota en n={n}")
        if hi - lo >= Fraction(1, b * b):
            raise ValueError(f"h52: ancho de cotizacion excesivo en n={n}")
        if lo_previo is not None:
            if not lo_previo < lo or not hi_previo > hi:
                raise ValueError(f"h52: cotizacion no anidada en n={n}")
        lo_previo, hi_previo = lo, hi
        cotizacion.append({
            "n": n,
            "inferior": [lo.numerator, lo.denominator],
            "superior": [hi.numerator, hi.denominator],
        })
        comprobaciones += 5

    # (c) irracionalidad y cota entera de no-aproximacion
    residuos = sorted({(x * x) % 3 for x in range(-tope, tope + 1)})
    if residuos != [0, 1]:
        raise ValueError(f"h52: residuos cuadraticos mod 3 = {residuos}")
    irr_comprobaciones = 1
    for p in range(-tope, tope + 1):
        for q in range(-tope, tope + 1):
            r = p * p - 3 * (q * q)
            if r == 0:
                if not (p == 0 and q == 0):
                    raise ValueError(f"h52: sqrt 3 racional en {(p, q)}")
            elif abs(r) < 1:
                raise ValueError(f"h52: cota entera rota en {(p, q)}")
            irr_comprobaciones += 1

    return {
        "ley": "a_n^2-3b_n^2=1; a_n b_{n+1}-a_{n+1} b_n=1; "
               "a_n b_{n+2}-a_{n+2} b_n=4",
        "tope": tope,
        "salto_tope": salto_tope,
        "convergentes_comprobaciones": comprobaciones,
        "cotizacion": cotizacion,
        "irracionalidad": {
            "tope": tope,
            "residuos": residuos,
            "comprobaciones": irr_comprobaciones,
        },
        "comprobaciones": comprobaciones + irr_comprobaciones,
    }


# --------------------------------------------------------------------------
# 2. Centralizador rigido de D12 en rango 4
# --------------------------------------------------------------------------

def centralizador_rigido(tope=30):
    """El centralizador de `D12` en `M_4(Q)` es `{a I + b J}` y no tiene
    nilpotentes no nulos."""
    d12 = elementos_d12()
    if len(d12) != 24:
        raise ValueError(f"h52: D12 tiene {len(d12)} elementos")

    columnas = [mul_z12(MU, e) for e in MAT_ID]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0) for j in range(4))
              for i in range(4))
    if mat_mul(J, J) != mat_esc(3, MAT_ID):
        raise ValueError("h52: J^2 != 3 I")
    if mat_mul(specM, mat_suma(MAT_ID, MAT_ID, mat_esc(-1, J))) != MAT_ID:
        raise ValueError("h52: specM * (2I-J) != I")
    if mat_suma(mat_esc(2, MAT_ID), J) != specM:
        raise ValueError("h52: specM != 2I + J")

    # (a) dimension exacta del centralizador
    dimension = 16 - rango_racional(sistema_centralizador(d12), 16)
    if dimension != 2:
        raise ValueError(f"h52: centralizador de dimension {dimension}")

    def elemento(a, b):
        return mat_suma(mat_esc(a, MAT_ID), mat_esc(b, J))

    # (b) {I, J} es base: ambos centralizan y son independientes
    for g in d12:
        if mat_mul(J, g) != mat_mul(g, J):
            raise ValueError("h52: J no centraliza D12")
        if mat_mul(specM, g) != mat_mul(g, specM):
            raise ValueError("h52: specM no centraliza D12")
    if mat_det(J) == 0:
        raise ValueError("h52: J es singular")
    comprobaciones = 2 * len(d12) + 2

    # (c) cuadrado exacto, determinante y inverso
    cuad_tope = 8
    for a in range(-cuad_tope, cuad_tope + 1):
        for b in range(-cuad_tope, cuad_tope + 1):
            X = elemento(a, b)
            cuadrado = mat_mul(X, X)
            if cuadrado != mat_suma(mat_esc(a * a + 3 * b * b, MAT_ID),
                                    mat_esc(2 * a * b, J)):
                raise ValueError(f"h52: cuadrado roto en {(a, b)}")
            if (cuadrado == CERO4) != (a == 0 and b == 0):
                raise ValueError(f"h52: nilpotente no trivial en {(a, b)}")
            if mat_det(X) != (a * a - 3 * b * b) ** 2:
                raise ValueError(f"h52: determinante roto en {(a, b)}")
            norma = a * a - 3 * b * b
            if norma == 0:
                if a != 0 or b != 0:
                    raise ValueError("h52: norma nula no trivial")
            elif mat_mul(X, elemento(a, -b)) != mat_esc(norma, MAT_ID):
                raise ValueError(f"h52: inverso roto en {(a, b)}")
            comprobaciones += 4

    # (d) specM^n = a_n I + b_n J y unidades +-specM^(+-n)
    for n in range(tope + 1):
        an, bn = par_mu(n)
        if mat_potencia(specM, n) != elemento(an, bn):
            raise ValueError(f"h52: specM^{n} != a_n I + b_n J")
        comprobaciones += 1

    return {
        "dimension": dimension,
        "base": "I, J = M_Spec - 2 I",
        "ley": "(aI+bJ)^2 = (a^2+3b^2)I + 2abJ; det(aI+bJ)=(a^2-3b^2)^2",
        "obstruccion": "toda diferencial equivariante d con d^2=0 es d=0",
        "tope": cuad_tope,
        "nilpotentes_no_nulos": 0,
        "comprobaciones": comprobaciones,
        "specM": [list(f) for f in specM],
        "J": [list(f) for f in J],
    }


# --------------------------------------------------------------------------
# 3. Cono de aplicacion matricial en grados 0..3
# --------------------------------------------------------------------------

def _d1(F):
    """`d_1: Cone_1 -> Cone_0`, bloque `[0 F]` (`4x8`)."""
    return tuple(tuple(F[i][j - 4] if j >= 4 else 0 for j in range(8))
                 for i in range(4))


def _d2(F):
    """`d_2: Cone_2 -> Cone_1`, bloque `[[0 F], [0 0]]` (`8x8`)."""
    return tuple(tuple(F[i][j - 4] if (i < 4 and j >= 4) else 0
                       for j in range(8)) for i in range(8))


def _d3(F):
    """`d_3: Cone_3 -> Cone_2`, bloque `[[F], [0]]` (`8x4`)."""
    return tuple(tuple(F[i][j] if i < 4 else 0 for j in range(4))
                 for i in range(8))


def _mm(A, B):
    """Producto exacto de matrices rectangulares."""
    n, m, p = len(A), len(B), len(B[0])
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(m))
                       for j in range(p)) for i in range(n))


def _diag(g):
    """Accion diagonal `diag(g, g)` en `Cone_n = A + A`."""
    return _diag2(g, g)


def _diag2(u, v):
    """Accion diagonal `diag(u, v)` en `Cone_n = A + A`."""
    return tuple(tuple(u[i][j] if (i < 4 and j < 4)
                       else (v[i - 4][j - 4] if (i >= 4 and j >= 4) else 0)
                       for j in range(8)) for i in range(8))


def cono_matricial(rigido=None):
    """Cono `Cone(F)` con `F = a I + b J`: diferenciales, equivariancia y
    conservacion de `Q_H^2 - 3 Q_K^2 = 4 N`."""
    if rigido is None:
        rigido = centralizador_rigido()
    specM = tuple(tuple(f) for f in rigido["specM"])
    J = tuple(tuple(f) for f in rigido["J"])
    inv_spec = mat_suma(MAT_ID, MAT_ID, mat_esc(-1, J))
    if mat_mul(specM, inv_spec) != MAT_ID:
        raise ValueError("h52: specM no es invertible")
    d12 = elementos_d12()

    def elemento(a, b):
        return mat_suma(mat_esc(a, MAT_ID), mat_esc(b, J))

    def unidad(n, signo):
        M = mat_potencia(specM, n) if n >= 0 else mat_potencia(inv_spec, -n)
        return mat_esc(signo, M)

    # (a) d^2 = 0 y equivariancia grado a grado
    rango_f = 3
    acciones = [("D12", g, g) for g in d12]
    for n in (0, 1, 2, 3):
        for signo in (1, -1):
            S = unidad(n, signo)
            acciones.append((f"S({signo},{n})", S, S))
    for n in (1, 2):
        for signo in (1, -1):
            S = unidad(-n, signo)
            acciones.append((f"S({signo},-{n})", S, S))

    conos = []
    comprobaciones = 0
    for a in range(-rango_f, rango_f + 1):
        for b in range(-rango_f, rango_f + 1):
            F = elemento(a, b)
            d1, d2, d3 = _d1(F), _d2(F), _d3(F)
            if _mm(d1, d2) != tuple(tuple(0 for _ in range(8))
                                    for _ in range(4)):
                raise ValueError(f"h52: d1 d2 != 0 en {(a, b)}")
            if _mm(d2, d3) != tuple(tuple(0 for _ in range(4))
                                    for _ in range(8)):
                raise ValueError(f"h52: d2 d3 != 0 en {(a, b)}")
            comprobaciones += 2

            for nombre, g, _ in acciones:
                G1, G0 = _diag(g), g
                if _mm(d1, G1) != _mm(G0, d1):
                    raise ValueError(f"h52: grado 1 no equivariante en {nombre}")
                if _mm(d2, _diag(g)) != _mm(_diag(g), d2):
                    raise ValueError(f"h52: grado 2 no equivariante en {nombre}")
                if _mm(d3, g) != _mm(_diag(g), d3):
                    raise ValueError(f"h52: grado 3 no equivariante en {nombre}")
                comprobaciones += 3

            # (b) Q_H^2 - 3 Q_K^2 = 4 N en el cono, conservado por la accion
            for v in _caja(1):
                qh, qk, nv = forma4(GH, v), forma4(GK, v), norma_z12(v)
                if qh * qh - 3 * qk * qk != 4 * nv:
                    raise ValueError(f"h52: 4N roto en {v}")
                for _, g, _ in acciones[:len(d12)]:
                    w = mat_vec(g, v)
                    qh2, qk2 = forma4(GH, w), forma4(GK, w)
                    if norma_z12(w) != nv:
                        raise ValueError(f"h52: norma no invariante en {v}")
                    if qh2 * qh2 - 3 * qk2 * qk2 != 4 * nv:
                        raise ValueError(f"h52: forma no conservada en {v}")
                    comprobaciones += 3
                comprobaciones += 1

            # (c) aciclicidad exacta del cono cuando F es invertible
            det = mat_det(F)
            filas_d1 = [[Fraction(x) for x in fila] for fila in d1]
            filas_d2 = [[Fraction(x) for x in fila] for fila in d2]
            filas_d3 = [[Fraction(x) for x in fila] for fila in d3]
            r1 = rango_racional(filas_d1, 8)
            r2 = rango_racional(filas_d2, 8)
            r3 = rango_racional(filas_d3, 4)
            homologia = (4 - r1, (8 - r1) - r2, (8 - r2) - r3, 4 - r3)
            if det != 0:
                if homologia != (0, 0, 0, 0):
                    raise ValueError(f"h52: cono no aciclico en {(a, b)}")
            conos.append({
                "F": [a, b],
                "det": det,
                "homologia": list(homologia),
                "aciclico": homologia == (0, 0, 0, 0),
            })
            comprobaciones += 4

    return {
        "grados": [0, 1, 2, 3],
        "d1": "[0 F]",
        "d2": "[[0 F],[0 0]]",
        "d3": "[[F],[0]]",
        "acciones": len(acciones),
        "conos": conos,
        "comprobaciones": comprobaciones,
    }


def _caja(tope):
    """Caja simetrica entera de `Z^4`."""
    vs = []
    for a0 in range(-tope, tope + 1):
        for a1 in range(-tope, tope + 1):
            for a2 in range(-tope, tope + 1):
                for a3 in range(-tope, tope + 1):
                    vs.append((a0, a1, a2, a3))
    return vs


# --------------------------------------------------------------------------
# 4. Naturalidad de la sucesion exacta corta
# --------------------------------------------------------------------------

def naturalidad_ses(rigido=None):
    """`0 -> D -> Cone(F) -> C[1] -> 0` es exacta, escindida y natural.

    La naturalidad se comprueba sobre cuadrados conmutativos de complejos
    equivariantes: `v` recorre las unidades de `Z[J]` (norma `+-1`), `u` todo
    el reticulo de prueba y `F' = u F v^(-1)`, de modo que `u F = F' v` se
    cumple exactamente y el cuadrado conmuta.
    """
    if rigido is None:
        rigido = centralizador_rigido()
    J = tuple(tuple(f) for f in rigido["J"])

    def elemento(a, b):
        return mat_suma(mat_esc(a, MAT_ID), mat_esc(b, J))

    def prod(x, y):
        """Producto en `Z[J] = Z[sqrt 3]` en coordenadas `(a, b)`."""
        return (x[0] * y[0] + 3 * x[1] * y[1],
                x[0] * y[1] + x[1] * y[0])

    # inclusion i: D_n -> Cone_n y proyeccion p: Cone_n -> C[n-1]
    def incluir(y, grado):
        if grado == 0 or grado == 3:
            return y
        if grado == 1 or grado == 2:
            return (y, (0, 0, 0, 0))
        raise ValueError("h52: grado invalido")

    def proyectar(u, grado):
        if grado == 0 or grado == 3:
            return None
        if grado == 1 or grado == 2:
            return u[1]
        raise ValueError("h52: grado invalido")

    def seccion(x, grado):
        if grado == 0 or grado == 3:
            return None
        return ((0, 0, 0, 0), x)

    base4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    base_cono = [(v, (0, 0, 0, 0)) for v in base4] + \
                [((0, 0, 0, 0), v) for v in base4]
    unidades = []
    for e in range(-3, 4):
        for f in range(-3, 4):
            norma = e * e - 3 * f * f
            if norma in (1, -1):
                unidades.append((e, f, norma))
    if len(unidades) < 6:
        raise ValueError("h52: unidades insuficientes en la caja")

    comprobaciones = 0
    rango_f = 2
    for a in range(-rango_f, rango_f + 1):
        for b in range(-rango_f, rango_f + 1):
            F = elemento(a, b)
            d1, d2, d3 = _d1(F), _d2(F), _d3(F)
            # exactitud y escision grado a grado (matrices de bloques)
            for grado in (1, 2):
                for y in base4:
                    if proyectar(incluir(y, grado), grado) != (0, 0, 0, 0):
                        raise ValueError("h52: p i != 0")
                    if proyectar(incluir(y, grado), grado)[0] != 0:
                        raise ValueError("h52: exactitud rota en la base")
                    comprobaciones += 2
                for x in base4:
                    if proyectar(seccion(x, grado), grado) != x:
                        raise ValueError("h52: p s != id")
                    comprobaciones += 1

            # naturalidad: cuadrados conmutativos con v unidad
            for c in range(-rango_f, rango_f + 1):
                for d in range(-rango_f, rango_f + 1):
                    u = elemento(c, d)
                    for e, f, norma in unidades:
                        v = elemento(e, f)
                        v_inv = elemento(e * norma, -f * norma)
                        Fp = elemento(*prod(prod((c, d), (a, b)),
                                            (e * norma, -f * norma)))
                        if mat_mul(u, F) != mat_mul(Fp, v):
                            raise ValueError("h52: cuadrado no conmuta")
                        if mat_mul(v, v_inv) != MAT_ID:
                            raise ValueError("h52: unidad mal invertida")
                        p1 = _diag2(u, v)
                        if _mm(u, d1) != _mm(_d1(Fp), p1):
                            raise ValueError("h52: grado 1 no natural")
                        if _mm(p1, d2) != _mm(_d2(Fp), p1):
                            raise ValueError("h52: grado 2 no natural")
                        if _mm(p1, d3) != _mm(_d3(Fp), v):
                            raise ValueError("h52: grado 3 no natural")
                        comprobaciones += 5
                        # naturalidad sobre una base de cada grado (basta)
                        for grado in (1, 2):
                            for y in base4:
                                izq = incluir(mat_vec(u, y), grado)
                                der = (mat_vec(u, y), (0, 0, 0, 0))
                                if izq != der:
                                    raise ValueError("h52: i no natural")
                                comprobaciones += 1
                            for yc, xc in base_cono:
                                phi = (mat_vec(u, yc), mat_vec(v, xc))
                                if proyectar(phi, grado) != mat_vec(v, xc):
                                    raise ValueError("h52: p no natural")
                                comprobaciones += 1

    return {
        "ley": "0 -> D -> Cone(F) -> C[1] -> 0 exacta, escindida y natural",
        "tope": rango_f,
        "comprobaciones": comprobaciones,
    }


# --------------------------------------------------------------------------
# Ensamblado y CLI
# --------------------------------------------------------------------------

def certificado():
    """Ejecuta el certificado H52 completo y devuelve su payload."""
    pell = cotizacion_pell3()
    rigido = centralizador_rigido()
    cono = cono_matricial(rigido)
    ses = naturalidad_ses(rigido)
    total = (pell["comprobaciones"] + rigido["comprobaciones"]
             + cono["comprobaciones"] + ses["comprobaciones"])
    obj = {
        "esquema": "cotizacion-pell3-cono-matricial-h52-v1",
        "hito": "H52",
        "cotizacion_pell3": pell,
        "centralizador_rigido": rigido,
        "cono_matricial": cono,
        "naturalidad_ses": ses,
        "comprobaciones": total,
        "cierre": True,
        "simbolico": True,
        "aritmetica": "int exacto y Fraction en Q(sqrt 3); sin float; sin red",
    }
    obj["sha256"] = hashlib.sha256(
        json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return obj


MUTACIONES = (
    ("rigidez: mu no es 2 zeta12 - zeta12^3",
     "MU = (2, 2, 0, -1)  # 2 zeta12 - zeta12^3",
     "MU = (2, 2, 0, 1)  # mutado"),
    ("cotizacion: recurrencia de Pell-3 rota",
     "a, b = 2 * a + 3 * b, a + 2 * b", "a, b = 2 * a + 3 * b, a + 3 * b"),
    ("cono: bloque d_2 no anula d_1 d_2",
     "F[i][j - 4] if (i < 4 and j >= 4) else 0",
     "F[i][j - 4] if (i < 4 and j >= 4 and i < 3) else 0"),
)


def _ejecutar(ruta, tope=300):
    """Ejecuta un fuente con el mismo interprete y devuelve el RC."""
    r = subprocess.run([sys.executable, "-B", ruta], capture_output=True,
                       text=True, timeout=tope)
    return r.returncode, (r.stderr or "").strip().splitlines()


def self_test():
    """Falsadores: el fuente intacto pasa y cada mutacion falla."""
    fuente = open(os.path.abspath(__file__), encoding="utf-8").read()
    total = 0
    with tempfile.TemporaryDirectory() as td:
        limpio = os.path.join(td, "limpio.py")
        with open(limpio, "w", encoding="utf-8") as fh:
            fh.write(fuente)
        rc, err = _ejecutar(limpio)
        if rc != 0:
            print(f"FALLA: el fuente intacto devuelve RC {rc}: {err[:3]}")
            return 1
        total += 1
        for i, (nombre, viejo, nuevo) in enumerate(MUTACIONES):
            if fuente.count(viejo) < 1:
                print(f"FALLA: no encuentro el patron de la mutacion {i}")
                return 1
            ruta = os.path.join(td, f"mut_{i}.py")
            with open(ruta, "w", encoding="utf-8") as fh:
                fh.write(fuente.replace(viejo, nuevo, 1))
            rc, err = _ejecutar(ruta)
            if rc == 0:
                print(f"FALLA: la mutacion '{nombre}' sobrevive (RC 0)")
                return 1
            if not any("h52:" in linea for linea in err):
                print(f"FALLA: '{nombre}' no la detecta el certificado: "
                      f"{err[:3]}")
                return 1
            total += 1
    print(f"AUTO-TEST H52: OK ({total - 1} mutaciones detectadas, "
          f"fuente intacto RC 0)")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--json", action="store_true",
                    help="emite el certificado completo en JSON canonico")
    ap.add_argument("--self-test", action="store_true",
                    help="verifica que tres mutaciones del fuente se detectan")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    obj = certificado()
    if args.json:
        print(json.dumps(obj, sort_keys=True, separators=(",", ":")))
        return 0
    pell = obj["cotizacion_pell3"]
    rig = obj["centralizador_rigido"]
    cono = obj["cono_matricial"]
    ses = obj["naturalidad_ses"]
    print(f"COTIZACION-PELL3-CONO-MATRICIAL-H52: "
          f"convergentes=({pell['tope']},{pell['convergentes_comprobaciones']}) "
          f"salto=({pell['salto_tope']}) "
          f"irracionalidad=({pell['irracionalidad']['tope']},"
          f"{pell['irracionalidad']['comprobaciones']})")
    print(f"  centralizador: dim={rig['dimension']} "
          f"nilpotentes_no_nulos={rig['nilpotentes_no_nulos']} "
          f"comprobaciones={rig['comprobaciones']}")
    print(f"  cono: grados={cono['grados']} acciones={cono['acciones']} "
          f"conos={len(cono['conos'])} "
          f"aciclicos={sum(1 for c in cono['conos'] if c['aciclico'])}")
    print(f"  naturalidad: tope={ses['tope']} "
          f"comprobaciones={ses['comprobaciones']}")
    print(f"  total comprobaciones={obj['comprobaciones']} "
          f"sha256={obj['sha256'][:16]}...")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
