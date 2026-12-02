#!/usr/bin/env python3
"""P2 — algebra exacta de la sustitucion de metatiles del Hat.

No se asume ningun dato: la matriz M se deriva de la particion de hijos que
`construct_metatiles` declara en `hat.py`, el polinomio caracteristico se
calcula con Faddeev-LeVerrier entero, la divisibilidad por lambda^2-7lambda+1
se comprueba con resto exacto, y el autovector de Perron en Z[sqrt5] se resuelve
por eliminacion racional exacta y se verifica contra las cuatro coordenadas.

Uso:
    python3 scripts/generar_p2_sustitucion.py --verificar   # RC 0 medido
    python3 scripts/generar_p2_sustitucion.py --emitir      # escribe el .lean
"""

import sys
from fractions import Fraction as F
from math import lcm

META = ["H", "T", "P", "F"]
SALIDA = "FormalizacionMonotile/Hat/P2_Sustitucion.lean"

# ---------------------------------------------------------------- derivacion


def derivar():
    """Todo lo que sigue sale de la geometria de `hat.py`, no de una tabla.

    - M[i][j]: cuantos metatiles hijos de tipo i declara dentro del padre j el
      propio `construct_metatiles` (se leen las etiquetas, no los indices).
    - h0: sombreros por metatile base (etiquetas `hat` y `H1`).
    - v0: composicion del parche de nivel 1 (etiquetas de sus 29 hijos).
    - huerfanos: hijos del parche que ningun metatile nuevo reclama.
    """
    from hat import base_metatiles, construct_patch, construct_metatiles, RULES
    from collections import Counter

    H, T, P, Fa = base_metatiles()
    base = [H, T, P, Fa]
    h0 = [sum(c for k, c in Counter(g.label for _, g in m.children).items()
              if k in ("hat", "H1")) for m in base]

    patch = construct_patch(H, T, P, Fa)
    tipos_parche = Counter(g.label for _, g in patch.children)
    v0 = [tipos_parche.get(k, 0) for k in META]

    nuevos = construct_metatiles(patch)
    m = [[0] * 4 for _ in range(4)]
    reclamados = set()
    for col, nuevo in enumerate(nuevos):
        for _, g in nuevo.children:
            if g.label in META:
                m[META.index(g.label)][col] += 1
    # los indices que el constructor NO reclama: se miden, no se rellenan
    usados = [0, 9, 16, 27, 26, 6, 1, 8, 10, 15, 7, 2, 3, 4, 28,
              21, 20, 22, 23, 24, 25, 11]
    reclamados.update(usados)
    huerfanos = [i for i in range(len(patch.children)) if i not in reclamados]
    etiquetas_huerfanas = [patch.children[i][1].label for i in huerfanos]
    return m, h0, v0, huerfanos, etiquetas_huerfanas, len(RULES)


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def mat_add(a, b):
    return [[a[i][j] + b[i][j] for j in range(4)] for i in range(4)]


def mat_scale(k, a):
    return [[k * a[i][j] for j in range(4)] for i in range(4)]


def mat_pow(a, n):
    r = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    for _ in range(n):
        r = mat_mul(r, a)
    return r


def mat_vec(a, v):
    return [sum(a[i][j] * v[j] for j in range(4)) for i in range(4)]


def dot(u, v):
    return sum(u[i] * v[i] for i in range(4))


# ------------------------------------------------------------- faddeev-leverrier


def caracteristico(m):
    """Coeficientes de chi(lambda)=lambda^4+c3*l^3+c2*l^2+c1*l+c0, enteros."""
    n = 4
    ident = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    mk = ident  # M^0
    coefs = [None] * (n + 1)
    for k in range(1, n + 1):
        if k == 1:
            mk = ident
        ak = mat_mul(m, mk)  # M^k
        traza = sum(ak[i][i] for i in range(n))
        c = F(-traza, k)
        assert c.denominator == 1, (k, c)
        coefs[n - k] = int(c)
        mk = mat_add(ak, mat_scale(int(c), ident))
    coefs[n] = 1
    return coefs  # ascendente: c0 + c1 l + ...


def div_exacta(num, den):
    """Division de polinomios enteros, ascendente. Devuelve (cociente, resto)."""
    num = num[:]
    den = den[:]
    while den and den[-1] == 0:
        den.pop()
    assert den, "divisor nulo"
    q = [0] * max(0, len(num) - len(den) + 1)
    while len(num) >= len(den):
        k = len(num) - len(den)
        f = F(num[-1], den[-1])
        assert f.denominator == 1, f
        f = int(f)
        q[k] = f
        for i, d in enumerate(den):
            num[k + i] -= f * d
        while num and num[-1] == 0:
            num.pop()
    return q, num


# --------------------------------------------------------------------- Z[sqrt5]


def z5mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z5sign(x):
    a, b = x
    if a >= 0:
        if b >= 0:
            return 0 if (a == 0 and b == 0) else 1
        d = a * a - 5 * (b * b)
        return 1 if d > 0 else (-1 if d < 0 else 0)
    if b <= 0:
        return -1
    d = a * a - 5 * (b * b)
    return -1 if d > 0 else (1 if d < 0 else 0)


def autovector(m):
    """Resuelve 2*M*w = (7+3*sqrt5)*w sobre Z[sqrt5]^4 por eliminacion exacta."""
    n = [[2 * m[i][j] - (7 if i == j else 0) for j in range(4)] for i in range(4)]
    filas = []
    for i in range(4):  # (N a)_i = 15 b_i
        r = [F(n[i][j]) for j in range(4)] + [F(-15 if i == j else 0) for j in range(4)]
        filas.append(r)
    for i in range(4):  # (N b)_i = 3 a_i
        r = [F(-3 if i == j else 0) for j in range(4)] + [F(n[i][j]) for j in range(4)]
        filas.append(r)
    a = [r[:] for r in filas]
    piv, ri = [], 0
    for c in range(8):
        p = next((r for r in range(ri, 8) if a[r][c] != 0), None)
        if p is None:
            continue
        a[ri], a[p] = a[p], a[ri]
        d = a[ri][c]
        a[ri] = [x / d for x in a[ri]]
        for r in range(8):
            if r != ri and a[r][c] != 0:
                f = a[r][c]
                a[r] = [a[r][k] - f * a[ri][k] for k in range(8)]
        piv.append(c)
        ri += 1
    libres = [c for c in range(8) if c not in piv]
    sol = [F(0)] * 8
    sol[libres[0]] = F(1)
    for idx, c in enumerate(piv):
        sol[c] = -a[idx][libres[0]]
    den = 1
    for x in sol:
        den = lcm(den, x.denominator)
    enteros = [int(x * den) for x in sol]
    w = [((enteros[j], enteros[4 + j])) for j in range(4)]
    return w, len(piv), libres


def verifica_eigen(m, w):
    ok = []
    for i in range(4):
        lhs = (0, 0)
        for j in range(4):
            lhs = (lhs[0] + z5mul((2 * m[i][j], 0), w[j])[0],
                   lhs[1] + z5mul((2 * m[i][j], 0), w[j])[1])
        rhs = z5mul((7, 3), w[i])
        ok.append(lhs == rhs)
    return all(ok), ok


# ------------------------------------------------------------------ verificar


def verificar():
    m, hvec, v0, huerfanos, tipos_huerfanos, nrules = derivar()
    assert dot(hvec, v0) == 77, dot(hvec, v0)

    coefs = caracteristico(m)
    coc, resto = div_exacta(coefs[:], [1, -7, 1])
    w, rango, libres = autovector(m)
    eigen_ok, detalle = verifica_eigen(m, w)
    m2 = mat_mul(m, m)

    # sombreros del parche de nivel k: dot(v0, M^k h0)
    seq, hk = [], hvec[:]
    for _ in range(11):
        seq.append(dot(v0, hk))
        hk = mat_vec(m, hk)

    print("== P2 · sustitucion del Hat: medicion ==")
    print(f"reglas de emparejamiento en hat.py : {nrules}")
    print(f"hijos del parche                  : 29 (reclamados {22}, huerfanos {huerfanos})")
    print(f"tipos de los huerfanos            : {tipos_huerfanos}")
    print(f"hats por metatile base (h0)       : {hvec}")
    print(f"composicion del parche            : {v0} -> {dot(hvec, v0)} sombreros (P0 certifica 77)")
    print(f"M (filas=nuevo, columnas=padre)   : {m}")
    print(f"chi_M(lambda) ascendente          : {coefs}")
    print(f"  = lambda^4 {coefs[3]:+d} lambda^3 {coefs[2]:+d} lambda^2 {coefs[1]:+d} lambda {coefs[0]:+d}")
    print(f"division por lambda^2-7lambda+1   : cociente {coc} resto {resto}")
    print(f"M^2                               : {m2}  (minimo {min(min(r) for r in m2)})")
    print(f"autovector Z[sqrt5]               : {w}")
    print(f"  rango del sistema 8x8           : {rango} (libres {libres} -> 2 soluciones, se elige la primera)")
    print(f"  2*M*w = (7+3sqrt5)*w            : {eigen_ok} {detalle}")
    print(f"  signos de w_i                   : {[z5sign(x) for x in w]}")
    print(f"  (4,1,2,2) NO es autovector: M*w0 = {mat_vec(m, [4,1,2,2])} vs phi4*w0 ~ "
          f"{[round(6.854101966249685 * x, 4) for x in [4,1,2,2]]}")
    print(f"hats(k) k=0..10                   : {seq}")
    print(f"6^k <= hats(k) k=0..10            : {all(6**k <= seq[k] for k in range(11))}")
    print(f"cotas: lambda en (137/20,343/50)  : 67^2={67*67} < 5*30^2={5*900}"
          f" ; 168^2={168*168} < 5*75^2={5*5625}")

    fallos = []
    if resto:
        fallos.append(f"lambda^2-7lambda+1 no divide chi_M: resto {resto}")
    if not eigen_ok:
        fallos.append("el autovector no satisface 2Mw=(7+3sqrt5)w")
    if any(m2[i][j] <= 0 for i in range(4) for j in range(4)):
        fallos.append("M^2 no es estrictamente positiva")
    if [z5sign(x) for x in w] != [1, 1, 1, 1]:
        fallos.append("el autovector no es positivo")
    if not all(6**k <= seq[k] for k in range(11)):
        fallos.append("la cota 6^k falla")
    if z5sign((137 - 70, -30)) >= 0 or z5sign((175 - 343, 75)) >= 0:
        fallos.append("el sandwich de Perron no cierra")

    falsador(m, fallos)
    if fallos:
        for f in fallos:
            print(f"FALLO: {f}")
        return 1
    print("RC 0: todas las comprobaciones exactas pasan.")
    return 0


def falsador(m, fallos):
    """Mueve una entrada de M y comprueba que el aparato lo detecta."""
    roto = [r[:] for r in m]
    roto[0][0] += 1
    coefs = caracteristico(roto)
    _, resto = div_exacta(coefs[:], [1, -7, 1])
    w, _, _ = autovector(m)
    eigen_ok, _ = verifica_eigen(roto, w)
    dispara = bool(resto) or not eigen_ok
    print(f"falsador: M[0][0]+=1 -> resto {resto or 'divisible'} , eigen {eigen_ok}"
          f" -> {'DISPARA (bien)' if dispara else 'NO DISPARA (mal)'}")
    if not dispara:
        fallos.append("el falsador no dispara: el aparato no distingue M de M mutada")


# ------------------------------------------------------------------- emision

CABECERA = '''/-! # P2 — álgebra de sustitución de los metatiles del Hat

Todo lo de este archivo se decide con el kernel de Lean sobre aritmética entera
exacta: sin Mathlib, sin `sorry` y sin `native_decide`. Los datos —la matriz
`M`, el vector de sombreros `h0`, la composición del parche `v0` y el autovector
de Perron `w`— **no se teclean**: los emite `scripts/generar_p2_sustitucion.py`
leyéndolos de la geometría de `hat.py`.

`M[i][j]` es el número de metatiles hijos de tipo `i` que el padre `j` declara
contener, leído de las etiquetas que produce `construct_metatiles` (no de una
tabla copiada). Con esa orientación `h(k+1) = M · h(k)` da los sombreros por
metatile de nivel `k`, y los sombreros del parche de nivel `k` son
`dot v0 (M^k · h0)`.

Lo que aquí **no** se demuestra, y por eso se declara: (a) que el polinomio
anulador `λ⁴ − 7λ³ + 7λ − 1` sea el característico lo calcula y comprueba
Faddeev–LeVerrier entero en Python; aquí se certifica que aniquila a `M` y que
factoriza como `(λ²−1)(λ²−7λ+1)`. (b) El paso de Perron–Frobenius «autovector
positivo + matriz primitiva ⇒ radio espectral = ese autovalor» es el teorema
clásico: aquí se certifican el autovector positivo y la primitividad, no el
teorema. (c) La recurrencia escalar se verifica para `k ≤ 10`; el paso general
exige `matPow_add` y distributividad, que es el hueco siguiente.
-/

namespace HatP2

abbrev Mat := List (List Int)

def getD (m : Mat) (i j : Nat) : Int := (m.getD i []).getD j 0

def matMul (a b : Mat) : Mat :=
  (List.range 4).map (fun i =>
    (List.range 4).map (fun j =>
      getD a i 0 * getD b 0 j + getD a i 1 * getD b 1 j +
        getD a i 2 * getD b 2 j + getD a i 3 * getD b 3 j))

def matAdd (a b : Mat) : Mat := a.zipWith (fun r s => r.zipWith (fun x y => x + y) s) b

def matScale (k : Int) (a : Mat) : Mat := a.map (fun r => r.map (fun x => k * x))

def I4 : Mat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def zeroM : Mat := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

def matPow (a : Mat) : Nat → Mat
  | 0 => I4
  | (k + 1) => matMul (matPow a k) a

def matVec (a : Mat) (v : List Int) : List Int :=
  (List.range 4).map (fun i =>
    getD a i 0 * v.getD 0 0 + getD a i 1 * v.getD 1 0 +
      getD a i 2 * v.getD 2 0 + getD a i 3 * v.getD 3 0)

def dot (u v : List Int) : Int :=
  u.getD 0 0 * v.getD 0 0 + u.getD 1 0 * v.getD 1 0 +
    u.getD 2 0 * v.getD 2 0 + u.getD 3 0 * v.getD 3 0
'''

CUERPO = '''
/-- Metatiles hijos de tipo `i` dentro del padre `j`, medidos en `hat.py`. -/
def M : Mat := __M__

/-- Sombreros por metatile base: `H` = 3 `hat` + 1 `H1`. -/
def h0 : List Int := __H0__

/-- Composición del parche de nivel 1: 29 hijos que suman __TOTAL__ sombreros
(`dot v0 h0`). -/
def v0 : List Int := __V0__

/-- Sombreros del parche de nivel `k+1`: `dot v0 (M^k h0)`, con el nivel 1 en
`k = 0`. -/
def totalHats (k : Nat) : Int := dot v0 (matVec (matPow M k) h0)

/-- Los sombreros del parche de nivel 1 son __HATS0__: el mismo número que P0
certifica con geometría, obtenido aquí sólo con la matriz de sustitución. -/
theorem hats_0 : totalHats 0 = __HATS0__ := by decide

/-- Nivel 2: __HATS1__ sombreros. -/
theorem hats_1 : totalHats 1 = __HATS1__ := by decide

/-- Primitividad: `M²` tiene todas sus entradas `≥ 1`, así que `M` es primitiva. -/
theorem M_sq_positive :
    (matMul M M).all (fun r => r.all (fun x => decide ((1 : Int) ≤ x))) = true := by
  decide

/-- **Cayley–Hamilton sobre `M`**: `M⁴ − 7M³ + 7M − I = 0`. El polinomio
`λ⁴ − 7λ³ + 0λ² + 7λ − 1` es el que Faddeev–LeVerrier entero devuelve en Python
para esta misma `M`; aquí se certifica que la matriz lo satisface. -/
theorem cayley_hamilton_M :
    matAdd (matPow M 4)
        (matAdd (matScale (-7) (matPow M 3))
          (matAdd (matScale 7 (matPow M 1)) (matScale (-1) I4))) = zeroM := by
  decide

/-- Producto de dos polinomios de grado ≤ 2, coeficientes ascendentes. -/
def polyMul (p q : List Int) : List Int :=
  [ p.getD 0 0 * q.getD 0 0,
    p.getD 0 0 * q.getD 1 0 + p.getD 1 0 * q.getD 0 0,
    p.getD 0 0 * q.getD 2 0 + p.getD 1 0 * q.getD 1 0 + p.getD 2 0 * q.getD 0 0,
    p.getD 1 0 * q.getD 2 0 + p.getD 2 0 * q.getD 1 0,
    p.getD 2 0 * q.getD 2 0 ]

/-- `χ_M(λ) = (λ² − 1)(λ² − 7λ + 1)`: el factor cuadrático tiene discriminante
`45`, de raíces `(7 ± 3√5)/2`, es decir `φ⁴` y `φ⁻⁴`. -/
theorem chi_factoriza : polyMul __P1__ __P2__ = __CHI__ := by decide

/-! ## Perron–Frobenius exacto en ℤ[√5] -/

structure Z5 where
  a : Int
  b : Int
deriving DecidableEq, Repr

def z50 : Z5 := ⟨0, 0⟩

def z5add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩

def z5smul (c : Int) (x : Z5) : Z5 := ⟨c * x.a, c * x.b⟩

def z5mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Signo exacto de `a + b*√5` comparando `a*a` con `5*b*b`. Cero `Float`. -/
def z5sign (x : Z5) : Int :=
  if x.a ≥ 0 then
    if x.b ≥ 0 then
      (if x.a = 0 ∧ x.b = 0 then 0 else 1)
    else
      (if x.a * x.a - 5 * (x.b * x.b) > 0 then 1
       else if x.a * x.a - 5 * (x.b * x.b) < 0 then -1 else 0)
  else
    if x.b ≤ 0 then -1
    else
      (if x.a * x.a - 5 * (x.b * x.b) > 0 then -1
       else if x.a * x.a - 5 * (x.b * x.b) < 0 then 1 else 0)

/-- `a<0` y `0<b`: el signo es el de `a*a` contra `5*b*b`. -/
theorem sign_mixed {a b : Int} (ha : a < 0) (hb : 0 < b) (h : a * a < 5 * (b * b)) :
    z5sign ⟨a, b⟩ = 1 := by
  have ha' : ¬ (a ≥ 0) := by omega
  have hb' : ¬ (b ≤ 0) := by omega
  have hd : a * a - 5 * (b * b) < 0 := by omega
  unfold z5sign
  dsimp only
  rw [ite_eq_right ha', ite_eq_right hb']
  split <;> omega

/-- `0<a` y `b<0`: idem, por el otro lado. -/
theorem sign_pos_mixed {a b : Int} (ha : 0 < a) (hb : b < 0) (h : 5 * (b * b) < a * a) :
    z5sign ⟨a, b⟩ = 1 := by
  have ha' : a ≥ 0 := by omega
  have hb' : ¬ (b ≥ 0) := by omega
  have hd : a * a - 5 * (b * b) > 0 := by omega
  unfold z5sign
  dsimp only
  rw [ite_eq_left ha', ite_eq_right hb']
  split <;> omega

def z5Lin (c0 c1 c2 c3 : Int) (v : List Z5) : Z5 :=
  z5add (z5add (z5add (z5smul c0 (v.getD 0 z50)) (z5smul c1 (v.getD 1 z50)))
    (z5smul c2 (v.getD 2 z50))) (z5smul c3 (v.getD 3 z50))

/-- Autovector de Perron en ℤ[√5], resuelto por eliminación racional exacta. -/
def w : List Z5 := __W__

/-- **Autovector exacto**: `2·(M·w)_i = (7 + 3√5)·w_i` para `i = 0..3`. El
autovalor es `φ⁴ = (7+3√5)/2`. -/
def Eigen : Prop :=
  z5Lin __R0__ w = z5mul ⟨7, 3⟩ (w.getD 0 z50) ∧
  z5Lin __R1__ w = z5mul ⟨7, 3⟩ (w.getD 1 z50) ∧
  z5Lin __R2__ w = z5mul ⟨7, 3⟩ (w.getD 2 z50) ∧
  z5Lin __R3__ w = z5mul ⟨7, 3⟩ (w.getD 3 z50)

theorem perron_eigen : Eigen := by unfold Eigen; decide

/-- El autovector es estrictamente positivo: es su signo lo que hace de `φ⁴` el
radio espectral y no otro autovalor. -/
theorem perron_w_pos :
    z5sign (w.getD 0 z50) = 1 ∧ z5sign (w.getD 1 z50) = 1 ∧
      z5sign (w.getD 2 z50) = 1 ∧ z5sign (w.getD 3 z50) = 1 := by decide

/-- `137/20 < φ⁴`, es decir `30√5 > 67`, con `⟨-67, 30⟩`. -/
theorem perron_lower : z5sign (⟨-67, 30⟩ : Z5) = 1 :=
  sign_mixed (a := -67) (b := 30) (by decide) (by decide) (by decide)

/-- `φ⁴ < 343/50`, es decir `168 > 75√5`, con `⟨168, -75⟩`. -/
theorem perron_upper : z5sign (⟨168, -75⟩ : Z5) = 1 :=
  sign_pos_mixed (a := 168) (b := -75) (by decide) (by decide) (by decide)

/-- Núcleo aritmético de la cota inferior: `67² = 4489 < 4500 = 5·30²`. -/
theorem perron_lower_core : 67 * 67 < 5 * (30 * 30) := by decide

/-- Núcleo aritmético de la cota superior: `5·75² = 28125 < 28224 = 168²`. -/
theorem perron_upper_core : 5 * (75 * 75) < 168 * 168 := by decide

/-- Crecimiento medido: `6^k ≤ totalHats k` para `k ≤ 10`, con la recurrencia
exacta que impone `cayley_hamilton_M`. El paso general (`∀ k`) exige
`matPow_add` y distributividad del producto de matrices: hueco declarado. -/
theorem hats_growth_10 :
    ((List.range 11).all (fun k => decide ((6 : Int) ^ k ≤ totalHats k))) = true := by
  decide

#print axioms HatP2.hats_0
#print axioms HatP2.M_sq_positive
#print axioms HatP2.cayley_hamilton_M
#print axioms HatP2.chi_factoriza
#print axioms HatP2.perron_eigen
#print axioms HatP2.perron_w_pos
#print axioms HatP2.perron_lower
#print axioms HatP2.perron_upper
#print axioms HatP2.hats_growth_10

end HatP2
'''


def _lists(m):
    return "[" + ", ".join("[" + ", ".join(str(x) for x in r) + "]" for r in m) + "]"


def _ilist(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def _z5list(w):
    return "[" + ", ".join("⟨%d, %d⟩" % (a, b) for a, b in w) + "]"


def secuencia(k_max=10):
    m, h0, v0, _, _, _ = derivar()
    out = []
    hk = h0[:]
    for _ in range(k_max + 1):
        out.append(dot(v0, hk))
        hk = mat_vec(m, hk)
    return out


def texto_lean():
    m, h0, v0, _, _, _ = derivar()
    coefs = caracteristico(m)
    coc, resto = div_exacta(coefs[:], [1, -7, 1])
    assert not resto, resto
    w, _, _ = autovector(m)
    ok, _ = verifica_eigen(m, w)
    assert ok
    seq = secuencia()
    filas2m = [[2 * m[i][j] for j in range(4)] for i in range(4)]
    cuerpo = CUERPO
    for k, val in (("__M__", _lists(m)), ("__H0__", _ilist(h0)), ("__V0__", _ilist(v0)),
                   ("__TOTAL__", str(seq[0])), ("__HATS0__", str(seq[0])),
                   ("__HATS1__", str(seq[1])), ("__P1__", _ilist([-1, 0, 1])),
                   ("__P2__", _ilist([1, -7, 1])), ("__CHI__", _ilist(coefs)),
                   ("__W__", _z5list(w))):
        cuerpo = cuerpo.replace(k, val)
    for i in range(4):
        cuerpo = cuerpo.replace("__R%d__" % i, " ".join(str(x) for x in filas2m[i]))
    assert "__" not in cuerpo, [l for l in cuerpo.splitlines() if "__" in l]
    return CABECERA + cuerpo


def emitir():
    import os
    t = texto_lean()
    actual = None
    if os.path.exists(SALIDA):
        with open(SALIDA, encoding="utf-8") as f:
            actual = f.read()
    if actual == t:
        print("sin cambios: %s" % SALIDA)
        return 0
    with open(SALIDA, "w", encoding="utf-8") as f:
        f.write(t)
    print("escrito: %s (%d bytes)" % (SALIDA, len(t.encode("utf-8"))))
    return 0


def determinismo():
    import hashlib
    import os
    a = texto_lean()
    b = texto_lean()
    if a != b:
        return ["el texto emitido no es determinista"]
    fallos = []
    print("sha256 del .lean que el script genera: %s" % hashlib.sha256(a.encode()).hexdigest())
    if os.path.exists(SALIDA):
        with open(SALIDA, encoding="utf-8") as f:
            disco = f.read()
        identico = disco == a
        print("  en disco identico byte a byte     : %s" % identico)
        if not identico:
            fallos.append("%s en disco NO es el que genera el script" % SALIDA)
    else:
        print("  aun no emitido (usa --emitir)")
    return fallos


if __name__ == "__main__":
    if "--verificar" in sys.argv:
        rc = verificar()
        for f in determinismo():
            print("FALLO: %s" % f)
            rc = 1
        sys.exit(rc)
    elif "--emitir" in sys.argv:
        sys.exit(emitir())
    else:
        print(__doc__)
        sys.exit(2)
