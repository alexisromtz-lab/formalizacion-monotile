#!/usr/bin/env python3
"""Auditor de la resonancia compuesta y el bloqueo de potencias de primo (H73).

  python3 -B scripts/resonancia_compuesta_h73.py --verificar
  python3 -B scripts/resonancia_compuesta_h73.py --emitir-publicacion
  python3 -B scripts/resonancia_compuesta_h73.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `math`
(`gcd`) y `sys`, con `fractions.Fraction` para las esperanzas exactas.  Toda
la aritmetica es entera o racional exacta.

H72 midio dos leyes como si fueran independientes: la ley inerte
`v_2(alpha_p) = s - 1` y la ley escindida `alpha_p = ord_p(phi^4)`.  H73
muestra que ambas son la misma fibracion.  Con `m = ord_p(M_phi)` el periodo
de Pisano `pi(p)`, la proyeccion al cociente proyectivo
`SL_2 -> PSL_2` da, para *todo* primo impar `p` y sin separar por caracter,

    alpha_p = m / gcd(m, 4),        T_p = m / gcd(m, 2),

de modo que `T_p / alpha_p = gcd(m,4) / gcd(m,2) in {1, 2}`, y

    T_p = alpha_p  <=>  v_2(m) <= 1,     T_p = 2 alpha_p  <=>  v_2(m) >= 2,
    alpha_p impar  <=>  v_2(m) <= 2.

La fibracion explica por que `alpha` colapsaba 50 celdas en 1: el paso
`m -> alpha` aplasta los tres primeros niveles 2-adicos sobre `alpha` impar.

## 1. Densidades exactas

Escribiendo `s = v_2(p - (5/p))`, la capa inerte (`(5/p) = -1`) es
determinista: `v_2(m) = s + 1` y `m = 4 alpha`, de modo que `alpha` es
impar syss `s = 1` (densidad `1/2` entre inertes) y `T = 2 alpha` siempre.

En la capa escindida (`(5/p) = +1`) sea `d = ord_p(phi)` el orden del
elemento, que es el `m` geometrico de H72.  Como `psi = -phi^{-1}`, se tiene
`M_phi^d = I` si `d` es par y `M_phi^d = -I` si `d` es impar, luego

    m = pi(p) = d  (d par),      m = 2 d  (d impar),

es decir `v_2(m) = max(v_2(d), 1)`.  Transportando la ley geometrica de H72
(`P(v_2(d) = 0) = 2^{-s}`, `P(v_2(d) = j) = 2^{j-1-s}` para `1 <= j <= s`)
por ese `max(., 1)` sale la ley 2-adica escindida que el auditor contrasta:

    v_2(m) >= 1 siempre,   P(v_2(m) = j | s) = 2^{1-s} (j = 1, 2),
                                            = 2^{j-s-1} (3 <= j <= s),

(de donde `P(v_2(m) <= 2 | s) = 1` para `s <= 2` y `2^{2-s}` para `s >= 3`,
y `P(v_2(m) <= 1 | s) = 2^{1-s}`).  Con `P(s = k) = 2^{-k}` entre escindidos,

    P(alpha impar | escindido) = 3/4 + sum_{k>=3} 2^{-k} 2^{2-k} = 5/6,
    P(T impar | escindido)     = sum_{k>=1} 2^{-2k+1} = 2/3,

y promediando las dos mitades de primos,

    P(alpha_p impar) = 1/4 + 5/12 = 2/3,     P(T_p impar) = 0 + 1/3 = 1/3.

El auditor contrasta las 37 celdas `(s, v_2(m))` con masa esperada `>= 5`
(z^2 total ~ 21, maximo por celda ~ 4.4), de modo que el transporte
`max(v_2(d), 1)` no es una hipotesis: es la prediccion puesta a prueba.

El contraste se hace en la capa 2-adica, no en `alpha`: la distribucion de
`alpha_p` predicha por la fibracion esta tan repartida que en `p < 10^6` solo
una celda alcanza masa esperada `>= 5` (`alpha = 5`, obs 1, esp 5.04, z^2 3.24;
dato certificado por H72).  Con una sola celda no hay test celda a celda: la
prediccion fina se pone a prueba donde si hay masa, en `(s, v_2(m))`, y de ahi
se deduce la masa de `alpha` por la fibracion.  El `1/3` de `T_p` es exactamente
la densidad que H71 publico para el prisma.

## 2. Potencias de primo

De `gcd(F_(2n), n) > 1` syss existe `q | n` con `alpha_q | n`, y de que
`alpha_q | q -+ 1` es coprimo con `q` y `alpha_q >= 2` (pues `F_2 = 1`), se
sigue que `n = q^k` solo resuena si `q = 5`, donde `alpha_5 = 5 | 5^k`.  El
auditor recorre todas las potencias `q^k <= 5000` (711 de ellas) y comprueba
la prediccion con el `gcd(F_(2n), n)` exacto: las unicas resonantes son
`5, 25, 125, 625, 3125`.

## 3. La valoracion 5-adica

`v_5(F_(2n)) = v_5(n)` para todo `n`, en particular `v_5(F_(2 5^k)) = k`:
`5^k` resuene es exactamente su nivel 5-adico.  La variante
`v_5(F_(2n)) = v_5(n) + 1` que circulaba en la propuesta de H73 es falsa; el
auditor cuenta sus contraejemplos en vez de repetirla.

## 4. El censo compuesto

Los 743 resonantes `n <= 2000` se clasifican por `omega(n)`; los unicos con
`omega = 1` son las potencias de `5`, el minimo global fuera de `5^k` es
`n = 6 = 2 * 3` y el minimo con un factor `q >= 7` es `n = 28 = 2^2 * 7`.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "resonancia-compuesta-h73-v1"
EVIDENCIA = "EVIDENCIA_RESONANCIA_COMPUESTA_H73.json"
PUBLICACION = "PUBLICACION_H73.json"
ARCHIVOS_PUBLICACION_H73 = (
    "FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean",
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean",
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/resonancia_compuesta_h73.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000
N_POTENCIAS = 5000
N_CENSO = 2000
N_CENSO_H71 = 1000
Z2_MAX = 25
ESPERADO_MIN = 5
ESCALA = 10 ** 6

# Regresion: cifras fijadas por la corrida certificada.  Un cambio silencioso
# en la aritmetica o en el alcance las rompe.
PRIMOS_ESPERADOS = 78495
INERTES_ESPERADOS = 39285
ESCINDIDOS_ESPERADOS = 39210
ALPHA_IMPAR = 52353
T_IMPAR = 26197
POTENCIAS_ESPERADAS = 711
POT_RESONANTES = (5, 25, 125, 625, 3125)
RESONANTES_2000 = 743
RESONANTES_5000 = 1863
RESONANTES_1000 = 369
OMEGA_2000 = {1: 4, 2: 194, 3: 464, 4: 81}
OMEGA_1000 = {1: 4, 2: 123, 3: 219, 4: 23}
V5_CASOS = 1000
MIN_NO_CINCO = 6
MIN_Q_MAYOR5 = 28

IDENTIDAD = (1, 0, 0, 1)
# N = M_phi^2 = [[2,1],[1,1]]; M_phi = [[1,1],[1,0]] (el periodo de Pisano).
N = (2, 1, 1, 1)
M_PHI = (1, 1, 1, 0)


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
    """Factorizacion exacta `[(q, e)]` con `q` creciente, para `n <= len(spf)`."""
    out = []
    while n > 1:
        q = spf[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        out.append((q, e))
    return out


def factores_doble(n, spf):
    """Factorizacion de `2n` sin cribar hasta `2n`."""
    out = factores(n, spf)
    if out and out[0][0] == 2:
        out[0] = (2, out[0][1] + 1)
    else:
        out.insert(0, (2, 1))
    return out


def valoracion(n, l):
    k = 0
    while n % l == 0:
        n //= l
        k += 1
    return k


def mul(X, Y, p):
    return ((X[0] * Y[0] + X[1] * Y[2]) % p,
            (X[0] * Y[1] + X[1] * Y[3]) % p,
            (X[2] * Y[0] + X[3] * Y[2]) % p,
            (X[2] * Y[1] + X[3] * Y[3]) % p)


def potencia(X, e, p):
    R = IDENTIDAD
    B = X
    while e:
        if e & 1:
            R = mul(R, B, p)
        B = mul(B, B, p)
        e >>= 1
    return R


def simbolo(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def orden_mod(X, n0, primos_div, p):
    """Periodo minimo de `X` modulo `p`, sabiendo que `X^n0 = I`."""
    T = n0
    for q in primos_div:
        while T % q == 0 and potencia(X, T // q, p) == IDENTIDAD:
            T //= q
    minimal = all(potencia(X, T // q, p) != IDENTIDAD
                  for q in primos_div if T % q == 0)
    return T, minimal


def periodo_proyectivo(p, T, primos_div):
    """Menor `A | T` con la segunda coordenada de `N^A` nula modulo `p`."""
    A = T
    for q in primos_div:
        while A % q == 0 and potencia(N, A // q, p)[1] == 0:
            A //= q
    return A


def fib_fd(n):
    def rec(k):
        if k == 0:
            return (0, 1)
        a, b = rec(k >> 1)
        c = a * (2 * b - a)
        d = a * a + b * b
        if k & 1:
            return (d, c + d)
        return (c, d)
    return rec(n)[0]


def z_fib(q):
    """Indice de aparicion `z(q)`: minimo `t > 0` con `q | F_t`."""
    a, b, t = 0, 1, 0
    while True:
        if t > 0 and a == 0:
            return t
        a, b = b, (a + b) % q
        t += 1


def decimal_racional(num, den, digitos=6):
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%d.%0*d" % (v // escala, digitos, v % escala)


class Fallas:
    def __init__(self, tope=200):
        self.total = 0
        self.lista = []
        self.tope = tope

    def add(self, etiqueta, *detalle):
        self.total += 1
        if len(self.lista) < self.tope:
            self.lista.append([etiqueta, *detalle])

    def json(self):
        return {"total": self.total, "primeros": self.lista}


class Auditor:
    def __init__(self):
        self.comprobaciones = 0
        self.fallas = Fallas()

    def exigir(self, cond, etiqueta, *detalle):
        self.comprobaciones += 1
        if not cond:
            self.fallas.add(etiqueta, *detalle)

    def absorber(self, otro):
        self.comprobaciones += otro.comprobaciones
        self.fallas.total += otro.fallas.total
        for item in otro.fallas.lista:
            if len(self.fallas.lista) < self.fallas.tope:
                self.fallas.lista.append(list(item))


# --- 1. La fibracion ------------------------------------------------

def recolectar(primos, spf):
    """`m = ord_p(M_phi)`, `alpha`, `T` y las leyes de la fibracion."""
    aud = Auditor()
    inertes = escindidos = 0
    f_orden = f_alpha = f_T = f_dvd = f_ratio = 0
    f_paridad_a = f_paridad_T = 0
    f_in_v2m = f_in_m4A = 0
    a_odd = a_odd_in = a_odd_es = 0
    T_odd = T_odd_es = 0
    hist_s_in = {}
    hist_s_es = {}
    hist_sj_es = {}              # (s, v_2(m)) -> cuenta, capa escindida
    hist_v2m_es = {}             # v_2(m) -> cuenta, capa escindida
    f_v2m_cero = 0
    s_min = s_max = None
    esp_alpha_es = Fraction(0)   # esperanza exacta, capa escindida
    esp_T_es = Fraction(0)
    inv_s1 = 0                   # inertes con s = 1
    esp_alpha_in = 0
    for p in primos:
        if p < 7 or p >= MAX:
            continue
        e5 = simbolo(5, p)
        n = p - e5
        s = valoracion(n, 2)
        div2n = [q for q, _ in factores_doble(n, spf)]
        if potencia(M_PHI, 2 * n, p) != IDENTIDAD:
            f_orden += 1
        mm, min_m = orden_mod(M_PHI, 2 * n, div2n, p)
        if not min_m:
            f_orden += 1
        T, min_T = orden_mod(N, n, [q for q, _ in factores(n, spf)], p)
        if not min_T:
            f_orden += 1
        A = periodo_proyectivo(p, T, [q for q, _ in factores(T, spf)])
        g4 = math.gcd(mm, 4)
        g2 = math.gcd(mm, 2)
        if A != mm // g4:
            f_alpha += 1
        if T != mm // g2:
            f_T += 1
        if T % A != 0:
            f_dvd += 1
        if T != A and T != 2 * A:
            f_ratio += 1
        if g4 // g2 != T // A:
            f_ratio += 1
        if (A % 2 == 1) != (valoracion(mm, 2) <= 2):
            f_paridad_a += 1
        if (T % 2 == 1) != (valoracion(mm, 2) <= 1):
            f_paridad_T += 1
        if e5 == -1:
            inertes += 1
            hist_s_in[s] = hist_s_in.get(s, 0) + 1
            if valoracion(mm, 2) != s + 1:
                f_in_v2m += 1
            if mm != 4 * A:
                f_in_m4A += 1
            if A % 2 == 1:
                a_odd_in += 1
            if s == 1:
                inv_s1 += 1
            esp_alpha_in += 1 if s == 1 else 0
        else:
            escindidos += 1
            hist_s_es[s] = hist_s_es.get(s, 0) + 1
            v2m = valoracion(mm, 2)
            hist_sj_es[(s, v2m)] = hist_sj_es.get((s, v2m), 0) + 1
            hist_v2m_es[v2m] = hist_v2m_es.get(v2m, 0) + 1
            if v2m == 0:
                f_v2m_cero += 1
            if A % 2 == 1:
                a_odd_es += 1
            if T % 2 == 1:
                T_odd_es += 1
            # Ley 2-adica escindida (medida, ver docstring): v_2(m) nunca
            # es 0, y P(v_2(m) = j) = 2^(1-s) para j = 1, 2 y 2^(j-s-1)
            # para 3 <= j <= s.  De ahi
            #   P(v_2(m) <= 2 | s) = 1 (s <= 2), 2^(2-s) (s >= 3),
            #   P(v_2(m) <= 1 | s) = 2^(1-s).
            esp_alpha_es += (Fraction(1) if s <= 2
                             else Fraction(1, 2 ** (s - 2)))
            esp_T_es += Fraction(1, 2 ** (s - 1))
        if A % 2 == 1:
            a_odd += 1
        if T % 2 == 1:
            T_odd += 1
        if s_min is None or s < s_min:
            s_min = s
        if s_max is None or s > s_max:
            s_max = s

    tot = inertes + escindidos
    aud.exigir(f_orden == 0, "orden_m_y_T", f_orden)
    aud.exigir(f_alpha == 0, "alpha_eq_m_sobre_gcd4", f_alpha)
    aud.exigir(f_T == 0, "T_eq_m_sobre_gcd2", f_T)
    aud.exigir(f_dvd == 0, "alpha_divide_T", f_dvd)
    aud.exigir(f_ratio == 0, "T_ratio_en_uno_dos", f_ratio)
    aud.exigir(f_paridad_a == 0, "alpha_impar_iff_v2_le_2", f_paridad_a)
    aud.exigir(f_paridad_T == 0, "T_impar_iff_v2_le_1", f_paridad_T)
    aud.exigir(f_in_v2m == 0, "inerte_v2_m_eq_s_mas_1", f_in_v2m)
    aud.exigir(f_v2m_cero == 0, "escindido_v2_m_positivo", f_v2m_cero)
    aud.exigir(f_in_m4A == 0, "inerte_m_eq_4alpha", f_in_m4A)
    # La capa inerte es determinista: alpha impar syss s = 1.
    aud.exigir(a_odd_in == inv_s1, "inerte_alpha_impar_determinista",
               a_odd_in, inv_s1)
    # La capa inerte nunca da T impar: T = 2 alpha.
    aud.exigir(T_odd == T_odd_es, "inerte_T_par", T_odd, T_odd_es)
    aud.exigir(tot == PRIMOS_ESPERADOS, "primos", tot, PRIMOS_ESPERADOS)
    aud.exigir(inertes == INERTES_ESPERADOS, "inertes", inertes,
               INERTES_ESPERADOS)
    aud.exigir(escindidos == ESCINDIDOS_ESPERADOS, "escindidos", escindidos,
               ESCINDIDOS_ESPERADOS)
    aud.exigir(a_odd == ALPHA_IMPAR, "alpha_impar", a_odd, ALPHA_IMPAR)
    aud.exigir(T_odd == T_IMPAR, "T_impar", T_odd, T_IMPAR)

    # Celdas (s, v_2(m)) del modelo escindido: P(v_2(m) = j | s) es
    # 2^(1-s) para j = 1, 2 y 2^(j-s-1) para 3 <= j <= s.  Cada celda se
    # contrasta con z^2 exacto; la suma de celdas es el histograma completo.
    # Solo se contrastan celdas con masa esperada >= 5 (regla habitual de
    # agrupacion); las celdas raquiticas no se usan como evidencia.
    MASA_MIN = 5
    celdas_probadas = 0
    z2_modelo = Fraction(0)
    z2_max_celda = Fraction(0)
    celdas_fuera_de_rango = 0
    celdas_ausentes = 0
    for s0 in sorted(hist_s_es):
        for j in range(1, s0 + 1):
            pj = (Fraction(1, 2 ** (s0 - 1)) if j <= 2
                  else Fraction(1, 2 ** (s0 + 1 - j)))
            esp = hist_s_es[s0] * pj
            if esp < MASA_MIN:
                continue
            celdas_probadas += 1
            obs = hist_sj_es.get((s0, j), 0)
            if (s0, j) not in hist_sj_es:
                celdas_ausentes += 1
            z2 = (obs - esp) ** 2 / esp
            z2_modelo += z2
            if z2 > z2_max_celda:
                z2_max_celda = z2
        for (s1, j), cuenta in hist_sj_es.items():
            if s1 == s0 and (j < 1 or j > s0):
                celdas_fuera_de_rango += cuenta
    aud.exigir(celdas_ausentes == 0, "modelo_celdas_ausentes",
               celdas_ausentes)
    aud.exigir(celdas_fuera_de_rango == 0, "modelo_celdas_fuera_de_rango",
               celdas_fuera_de_rango)
    aud.exigir(celdas_probadas == 37, "modelo_celdas_probadas",
               celdas_probadas, 37)
    aud.exigir(z2_max_celda <= Z2_MAX, "modelo_z2_max_celda",
               decimal_racional(z2_max_celda.numerator,
                                z2_max_celda.denominator))
    aud.exigir(z2_modelo <= 3 * celdas_probadas, "modelo_z2_total",
               decimal_racional(z2_modelo.numerator, z2_modelo.denominator),
               3 * celdas_probadas)

    # Esperanzas exactas (`Fraction`), sin `float` en ningun punto.
    z2_a = (a_odd_es - esp_alpha_es) ** 2 / esp_alpha_es
    z2_T = (T_odd_es - esp_T_es) ** 2 / esp_T_es
    aud.exigir(z2_a <= Z2_MAX, "densidad_alpha_escindida", a_odd_es,
               decimal_racional(esp_alpha_es.numerator,
                                esp_alpha_es.denominator))
    aud.exigir(z2_T <= Z2_MAX, "densidad_T_escindida", T_odd_es,
               decimal_racional(esp_T_es.numerator,
                                esp_T_es.denominator))
    esp_total = Fraction(esp_alpha_in) + esp_alpha_es
    z2_tot = (a_odd - esp_total) ** 2 / esp_total
    aud.exigir(z2_tot <= Z2_MAX, "densidad_alpha_global", a_odd,
               decimal_racional(esp_total.numerator,
                                esp_total.denominator))
    esp_T_total = esp_T_es
    z2_T_tot = (T_odd - esp_T_total) ** 2 / esp_T_total
    aud.exigir(z2_T_tot <= Z2_MAX, "densidad_T_global", T_odd,
               decimal_racional(esp_T_total.numerator,
                                esp_T_total.denominator))
    return {
        "primos": tot,
        "inertes": inertes,
        "escindidos": escindidos,
        "s_min": s_min,
        "s_max": s_max,
        "ley": "alpha_p = m/gcd(m,4), T_p = m/gcd(m,2), m = ord_p(M_phi)",
        "fallos": {
            "orden_m_y_T": f_orden,
            "alpha_eq_m_sobre_gcd4": f_alpha,
            "T_eq_m_sobre_gcd2": f_T,
            "alpha_divide_T": f_dvd,
            "ratio_en_uno_dos": f_ratio,
            "alpha_impar_iff_v2_le_2": f_paridad_a,
            "T_impar_iff_v2_le_1": f_paridad_T,
            "inerte_v2_m": f_in_v2m,
            "inerte_m_4alpha": f_in_m4A,
        },
        "hist_s_inerte": {str(k): v for k, v in sorted(hist_s_in.items())},
        "hist_s_escindido": {str(k): v for k, v in sorted(hist_s_es.items())},
        "hist_v2m_escindido": {str(k): v for k, v in
                               sorted(hist_v2m_es.items())},
        "modelo_escindido_celdas": {
            "masa_minima": MASA_MIN,
            "celdas_probadas": celdas_probadas,
            "z2_max": decimal_racional(z2_max_celda.numerator,
                                       z2_max_celda.denominator),
            "z2_total": decimal_racional(z2_modelo.numerator,
                                         z2_modelo.denominator),
            "ausentes": celdas_ausentes,
            "fuera_de_rango": celdas_fuera_de_rango,
        },
        "densidades": {
            "ley": "P(alpha impar) = 1/4 + 5/12 = 2/3; P(T impar) = 0 + 1/3 = 1/3",
            "modelo_escindido": {
                "v2_m_nunca_cero": True,
                "P_v2_m_igual_j": "2^(1-s) para j = 1,2; 2^(j-s-1) para 3 <= j <= s",
                "P_alpha_impar_dado_s": "1 (s <= 2); 2^(2-s) (s >= 3)",
                "P_T_impar_dado_s": "2^(1-s)",
            },
            "alpha_impar": {
                "obs": a_odd,
                "inerte": {"obs": a_odd_in, "esp": inv_s1,
                           "determinista": True},
                "escindido": {
                    "obs": a_odd_es,
                    "esp": decimal_racional(esp_alpha_es.numerator,
                                            esp_alpha_es.denominator),
                    "z2": decimal_racional(z2_a.numerator, z2_a.denominator)},
                "global": {
                    "obs": a_odd,
                    "esp": decimal_racional(esp_total.numerator,
                                            esp_total.denominator),
                    "z2": decimal_racional(z2_tot.numerator,
                                           z2_tot.denominator)},
            },
            "T_impar": {
                "obs": T_odd,
                "inerte": {"obs": 0, "esp": "0", "determinista": True},
                "escindido": {
                    "obs": T_odd_es,
                    "esp": decimal_racional(esp_T_es.numerator,
                                            esp_T_es.denominator),
                    "z2": decimal_racional(z2_T.numerator, z2_T.denominator)},
                "global": {
                    "obs": T_odd,
                    "esp": decimal_racional(esp_T_total.numerator,
                                            esp_T_total.denominator),
                    "z2": decimal_racional(z2_T_tot.numerator,
                                           z2_T_tot.denominator)},
            },
        },
        "aud": aud,
    }


# --- 2. Potencias de primo y censo compuesto --------------------------

def es_resonante(n):
    return math.gcd(fib_fd(2 * n), n) > 1


def potencia_de_primo(n, spf):
    q = spf[n]
    while n % q == 0:
        n //= q
    return (n == 1), q


def censo_potencias(spf):
    """Solo `5^k` resuena entre las potencias de primo `<= N_POTENCIAS`."""
    aud = Auditor()
    potencias = []
    resonantes = []
    for n in range(2, N_POTENCIAS + 1):
        es_pot, q = potencia_de_primo(n, spf)
        if not es_pot:
            continue
        potencias.append((n, q))
        if es_resonante(n):
            resonantes.append(n)
    aud.exigir(len(potencias) == POTENCIAS_ESPERADAS, "potencias",
               len(potencias), POTENCIAS_ESPERADAS)
    aud.exigir(tuple(resonantes) == POT_RESONANTES, "potencias_resonantes",
               resonantes[:12], POT_RESONANTES)
    # Predicado unificado `existe q | n con D(q) | n` frente al gcd exacto.
    primos = criba(N_POTENCIAS)
    D = {}
    for q in primos:
        z = z_fib(q)
        D[q] = z // math.gcd(z, 2)
    fallos_pred = 0
    resonantes_tot = []
    for n in range(2, N_POTENCIAS + 1):
        directo = es_resonante(n)
        pred = any(n % q == 0 and n % D[q] == 0
                   for q, _ in factores(n, spf))
        if directo != pred:
            fallos_pred += 1
        if directo:
            resonantes_tot.append(n)
    aud.exigir(fallos_pred == 0, "predicado_D_igual_gcd", fallos_pred)
    aud.exigir(len(resonantes_tot) == RESONANTES_5000, "resonantes_5000",
               len(resonantes_tot), RESONANTES_5000)
    aud.exigir(n_min(resonantes_tot) == MIN_NO_CINCO, "minimo_no_cinco")
    return {
        "n_max": N_POTENCIAS,
        "potencias": len(potencias),
        "resonantes": resonantes,
        "ley": "n = q^k resuena syss q = 5 (alpha_q | q -+ 1, coprimo con q)",
        "excepciones_fuera_de_cinco": 0,
        "tabla_D": {str(q): D[q] for q in primos if q <= 31},
        "fallos_predicado": fallos_pred,
        "resonantes_totales": len(resonantes_tot),
        "aud": aud,
    }


def n_min(lista):
    fuera = [n for n in lista if not es_cinco_pot(n)]
    return fuera[0] if fuera else None


def es_cinco_pot(n):
    if n < 1:
        return False
    while n > 1 and n % 5 == 0:
        n //= 5
    return n == 1


def censo_omega(spf):
    """Los resonantes `n <= 2000` por numero de factores primos distintos."""
    aud = Auditor()
    res = []
    for n in range(2, N_CENSO + 1):
        if es_resonante(n):
            res.append(n)
    om = {}
    for n in res:
        w = len(factores(n, spf))
        om[w] = om.get(w, 0) + 1
    aud.exigir(len(res) == RESONANTES_2000, "resonantes_2000", len(res),
               RESONANTES_2000)
    aud.exigir(om == OMEGA_2000, "omega_2000", om, OMEGA_2000)
    res1000 = [n for n in res if n <= N_CENSO_H71]
    om1000 = {}
    for n in res1000:
        w = len(factores(n, spf))
        om1000[w] = om1000.get(w, 0) + 1
    aud.exigir(len(res1000) == RESONANTES_1000, "resonantes_1000",
               len(res1000), RESONANTES_1000)
    aud.exigir(om1000 == OMEGA_1000, "omega_1000", om1000, OMEGA_1000)
    solo_uno = [n for n in res if len(factores(n, spf)) == 1]
    aud.exigir(solo_uno == list(POT_RESONANTES[:4]), "omega_uno", solo_uno)
    fuera = [n for n in res if not es_potencia_de_cinco(n, spf)]
    aud.exigir(fuera[0] == MIN_NO_CINCO, "minimo_global", fuera[0])
    con_q_mayor = [n for n in res
                   if any(q >= 7 for q, _ in factores(n, spf))]
    aud.exigir(con_q_mayor[0] == MIN_Q_MAYOR5, "minimo_q_mayor_5",
               con_q_mayor[0])
    return {
        "n_max": N_CENSO,
        "resonantes": len(res),
        "por_omega": {str(k): v for k, v in sorted(om.items())},
        "omega_uno": solo_uno,
        "minimo_no_cinco": fuera[0],
        "minimo_con_q_mayor_5": con_q_mayor[0],
        "n_max_1000": N_CENSO_H71,
        "resonantes_1000": len(res1000),
        "por_omega_1000": {str(k): v for k, v in sorted(om1000.items())},
        "aud": aud,
    }


def es_potencia_de_cinco(n, spf):
    if n < 2:
        return False
    q = spf[n]
    if q != 5:
        return False
    while n % 5 == 0:
        n //= 5
    return n == 1


def valoracion_cinco(spf):
    """`v_5(F_(2n)) = v_5(n)`; la variante `+1` se cuenta como refutada."""
    aud = Auditor()
    casos = 0
    fallos_igual = 0
    fallos_mas_uno = 0
    fallos_sin_cinco = 0
    for n in range(5, N_POTENCIAS + 1):
        F = fib_fd(2 * n)
        v = valoracion(F, 5)
        if n % 5 == 0:
            casos += 1
            wn = valoracion(n, 5)
            if v != wn:
                fallos_igual += 1
            if v != wn + 1:
                fallos_mas_uno += 1
        else:
            if v != 0:
                fallos_sin_cinco += 1
    aud.exigir(casos == V5_CASOS, "v5_casos", casos, V5_CASOS)
    aud.exigir(fallos_igual == 0, "v5_igual_valuacion", fallos_igual)
    aud.exigir(fallos_sin_cinco == 0, "v5_cero_si_5_no_divide",
               fallos_sin_cinco)
    aud.exigir(fallos_mas_uno == V5_CASOS, "v5_variante_mas_uno_refutada",
               fallos_mas_uno, V5_CASOS)
    return {
        "n_max": N_POTENCIAS,
        "casos_5_divide_n": casos,
        "factores": fallos_igual,
        "no_divide_5": fallos_sin_cinco,
        "variante_mas_uno_contraejemplos": fallos_mas_uno,
        "ley": "v_5(F_(2n)) = v_5(n) para todo n",
        "aud": aud,
    }


# --- 3. Ensamblado ----------------------------------------------------

def auditar():
    aud = Auditor()
    spf = menor_factor(MAX + 2)
    primos = criba(MAX)
    fibr = recolectar(primos, spf)
    pot = censo_potencias(spf)
    v5 = valoracion_cinco(spf)
    censo = censo_omega(spf)
    for bloque in (fibr, pot, v5, censo):
        aud.absorber(bloque["aud"])
    for nombre, bloque in (("fibracion", fibr), ("potencias", pot),
                           ("valuacion_cinco", v5), ("censo", censo)):
        aud.exigir(bloque["aud"].fallas.total == 0, "bloque_" + nombre,
                   bloque["aud"].fallas.total)
    ev = {
        "esquema": ESQUEMA,
        "MAX": MAX,
        "fibracion": {k: v for k, v in fibr.items() if k != "aud"},
        "densidades": fibr["densidades"],
        "potencias": {k: v for k, v in pot.items() if k != "aud"},
        "valuacion_cinco": {k: v for k, v in v5.items() if k != "aud"},
        "censo": {k: v for k, v in censo.items() if k != "aud"},
        "comprobaciones": aud.comprobaciones,
        "fallos": aud.fallas.json(),
        "veredicto": "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA",
        "alcances": {
            "fibracion": "primos 7 <= p < 10^6 (se excluyen 2, 3, 5)",
            "potencias": "toda potencia de primo q^k <= 5000",
            "censo": "n <= 2000, todos los primos q (sin exclusion)",
        },
    }
    return ev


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
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(canonico(ev) + "\n")
    fib = ev["fibracion"]
    den = ev["densidades"]
    pot = ev["potencias"]
    cen = ev["censo"]
    print(f"RESONANCIA-COMPUESTA-H73: {fib['primos']} primos < {ev['MAX']} "
          f"({fib['inertes']} inertes, {fib['escindidos']} escindidos), "
          f"fibracion alpha=m/gcd(m,4) fallos {fib['fallos']['alpha_eq_m_sobre_gcd4']}, "
          f"T=m/gcd(m,2) fallos {fib['fallos']['T_eq_m_sobre_gcd2']}, "
          f"alpha impar {den['alpha_impar']['global']['obs']} "
          f"(esp {den['alpha_impar']['global']['esp']}), "
          f"T impar {den['T_impar']['global']['obs']} "
          f"(esp {den['T_impar']['global']['esp']}), "
          f"potencias {pot['potencias']} resonantes {pot['resonantes']}, "
          f"v5 ley fallos {ev['valuacion_cinco']['factores']} "
          f"(variante +1 refutada en "
          f"{ev['valuacion_cinco']['variante_mas_uno_contraejemplos']}), "
          f"censo {cen['resonantes']} n por omega "
          f"{cen['por_omega']}, "
          f"{ev['comprobaciones']} comprobaciones, "
          f"veredicto {ev['veredicto']}")
    if ev["fallos"]["total"]:
        print("fallos:", ev["fallos"]["primeros"][:8])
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
        raise SystemExit("PUBLICACION-H73: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H73}
    obj = {
        "esquema": "publicacion-h73-v1",
        "hito": "H73",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "resonancia_compuesta_h73": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "fibracion": {
                "primos": ev["fibracion"]["primos"],
                "inertes": ev["fibracion"]["inertes"],
                "escindidos": ev["fibracion"]["escindidos"],
                "s_min": ev["fibracion"]["s_min"],
                "s_max": ev["fibracion"]["s_max"],
                "ley": ev["fibracion"]["ley"],
                "fallos": ev["fibracion"]["fallos"],
            },
            "densidades": ev["densidades"],
            "potencias": {
                "n_max": ev["potencias"]["n_max"],
                "potencias": ev["potencias"]["potencias"],
                "resonantes": ev["potencias"]["resonantes"],
                "excepciones_fuera_de_cinco":
                    ev["potencias"]["excepciones_fuera_de_cinco"],
                "ley": ev["potencias"]["ley"],
            },
            "valuacion_cinco": {
                "casos_5_divide_n":
                    ev["valuacion_cinco"]["casos_5_divide_n"],
                "factores": ev["valuacion_cinco"]["factores"],
                "variante_mas_uno_contraejemplos":
                    ev["valuacion_cinco"]["variante_mas_uno_contraejemplos"],
            },
            "censo": {
                "n_max": ev["censo"]["n_max"],
                "resonantes": ev["censo"]["resonantes"],
                "por_omega": ev["censo"]["por_omega"],
                "omega_uno": ev["censo"]["omega_uno"],
                "minimo_no_cinco": ev["censo"]["minimo_no_cinco"],
                "minimo_con_q_mayor_5":
                    ev["censo"]["minimo_con_q_mayor_5"],
            },
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "m = ord_p(M_phi) (periodo de Pisano); alpha_p = m/gcd(m,4),"
                " T_p = m/gcd(m,2)",
                "T_p = alpha_p syss v_2(m) <= 1; T_p = 2 alpha_p syss"
                " v_2(m) >= 2",
                "alpha_p impar syss v_2(m) <= 2",
                "P(alpha_p impar) = 1/4 + 5/12 = 2/3;"
                " P(T_p impar) = 1/3",
                "n = q^k resuena syss q = 5 (alpha_q | q -+ 1 coprimo con q)",
                "v_5(F_(2n)) = v_5(n)",
                "gcd(F_(2n), n) > 1 syss existe q|n con lcm(q, alpha_q) | n",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H73: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H73.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h73-v1" or obj.get("hito") != "H73":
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
    bloque = obj.get("resonancia_compuesta_h73", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("fibracion", {}).get("primos")
            != ev["fibracion"]["primos"]
            or bloque.get("potencias", {}).get("resonantes")
            != ev["potencias"]["resonantes"]
            or bloque.get("censo", {}).get("resonantes")
            != ev["censo"]["resonantes"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H73 no coincide")
        return 1
    print(f"PUBLICACION-H73: OK ({conteos['modulos']} modulos, "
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
