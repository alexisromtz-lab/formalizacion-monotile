"""Exact arithmetic in Q(sqrt 3), plus the affine geometry of hatviz.

A field element is a pair (u, v) of Fraction meaning  u + v*sqrt(3).
A point is such a pair in each coordinate, so a point is ((u,v),(u,v)).
No floats anywhere: every predicate below is decided exactly.
"""
from fractions import Fraction as F


class Q3:
    __slots__ = ("u", "v")

    def __init__(self, u, v=0):
        self.u = F(u)
        self.v = F(v)

    def __add__(self, o):
        o = asq3(o)
        return Q3(self.u + o.u, self.v + o.v)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.u, -self.v)

    def __sub__(self, o):
        o = asq3(o)
        return Q3(self.u - o.u, self.v - o.v)

    def __rsub__(self, o):
        return asq3(o) - self

    def __mul__(self, o):
        o = asq3(o)
        return Q3(self.u * o.u + 3 * self.v * o.v, self.u * o.v + self.v * o.u)

    __rmul__ = __mul__

    def inv(self):
        d = self.u * self.u - 3 * self.v * self.v
        if d == 0:
            raise ZeroDivisionError("not invertible in Q(sqrt 3)")
        return Q3(self.u / d, -self.v / d)

    def __truediv__(self, o):
        return self * asq3(o).inv()

    def __eq__(self, o):
        o = asq3(o)
        return self.u == o.u and self.v == o.v

    def __hash__(self):
        return hash((self.u, self.v))

    def __repr__(self):
        return f"({self.u}+{self.v}r3)"

    def is_zero(self):
        return self.u == 0 and self.v == 0

    def __lt__(self, o):
        return (self - asq3(o)).sign() < 0

    def __le__(self, o):
        return (self - asq3(o)).sign() <= 0

    def __gt__(self, o):
        return (self - asq3(o)).sign() > 0

    def __ge__(self, o):
        return (self - asq3(o)).sign() >= 0

    def sign(self):
        u, v = self.u, self.v
        if u == 0:
            return 0 if v == 0 else (1 if v > 0 else -1)
        if v == 0:
            return 1 if u > 0 else -1
        if (u > 0) == (v > 0):
            s = 1 if u > 0 else -1
            return s
        a, b = u * u, 3 * v * v
        if a == b:
            return 0
        if a > b:
            return 1 if u > 0 else -1
        return 1 if v > 0 else -1


def asq3(x):
    if isinstance(x, Q3):
        return x
    return Q3(x)


ZERO = Q3(0)
ONE = Q3(1)
HR3 = Q3(0, F(1, 2))          # sqrt(3)/2
UNIT = Q3(1, 0)


class Pt:
    __slots__ = ("x", "y")

    def __init__(self, x, y):
        self.x = asq3(x)
        self.y = asq3(y)

    def __add__(self, o):
        return Pt(self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return Pt(self.x - o.x, self.y - o.y)

    def __eq__(self, o):
        return self.x == o.x and self.y == o.y

    def __hash__(self):
        return hash((self.x, self.y))

    def __repr__(self):
        return f"[{self.x},{self.y}]"


def pt(x, y=0):
    return Pt(x, y)


def hexPt(x, y):
    # p5 hexPt: pt(x + 0.5*y, hr3*y)
    return Pt(Q3(x) + Q3(y) * Q3(F(1, 2)), Q3(y) * HR3)


# affine matrix [a, b, c, d, e, f] meaning x' = a x + b y + c, y' = d x + e y + f
IDENT = (ONE, ZERO, ZERO, ZERO, ONE, ZERO)


def mul(A, B):
    return (
        A[0] * B[0] + A[1] * B[3],
        A[0] * B[1] + A[1] * B[4],
        A[0] * B[2] + A[1] * B[5] + A[2],
        A[3] * B[0] + A[4] * B[3],
        A[3] * B[1] + A[4] * B[4],
        A[3] * B[2] + A[4] * B[5] + A[5],
    )


def inv(T):
    det = T[0] * T[4] - T[1] * T[3]
    return (
        T[4] / det,
        -T[1] / det,
        (T[1] * T[5] - T[2] * T[4]) / det,
        -T[3] / det,
        T[0] / det,
        (T[2] * T[3] - T[0] * T[5]) / det,
    )


def transPt(M, P):
    return Pt(M[0] * P.x + M[1] * P.y + M[2], M[3] * P.x + M[4] * P.y + M[5])


def matchSeg(p, q):
    return (q.x - p.x, p.y - q.y, p.x, q.y - p.y, q.x - p.x, p.y)


def matchTwo(p1, q1, p2, q2):
    return mul(matchSeg(p2, q2), inv(matchSeg(p1, q1)))


def ttrans(tx, ty):
    return (ONE, ZERO, asq3(tx), ZERO, ONE, asq3(ty))


def rot_k(k):
    """Exact rotation by k*pi/3: complex power of exp(i pi/3)."""
    c, s = Q3(F(1, 2)), Q3(0, F(1, 2))
    rc, rs = Q3(1), Q3(0)
    n = abs(k)
    for _ in range(n):
        rc, rs = rc * c - rs * s, rc * s + rs * c
    if k < 0:
        rs = -rs
    return (rc, -rs, ZERO, rs, rc, ZERO)


def rotAbout(p, k):
    return mul(ttrans(p.x, p.y), mul(rot_k(k), ttrans(-p.x, -p.y)))


def intersect(p1, q1, p2, q2):
    d = (q2.y - p2.y) * (q1.x - p1.x) - (q2.x - p2.x) * (q1.y - p1.y)
    uA = ((q2.x - p2.x) * (p1.y - p2.y) - (q2.y - p2.y) * (p1.x - p2.x)) / d
    return Pt(p1.x + uA * (q1.x - p1.x), p1.y + uA * (q1.y - p1.y))


# ---------------------------------------------------------------- predicates


def cross3(o, a, b):
    """Signed area*2 of triangle (o,a,b) as an element of Q(sqrt 3)."""
    return (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)


def area2(poly):
    s = ZERO
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        s = s + (p.x * q.y - q.x * p.y)
    return s


def seg_proper_cross(a, b, c, d):
    """Do segments ab and cd cross at a point interior to both?"""
    d1 = cross3(a, b, c).sign()
    d2 = cross3(a, b, d).sign()
    d3 = cross3(c, d, a).sign()
    d4 = cross3(c, d, b).sign()
    return d1 * d2 < 0 and d3 * d4 < 0


def on_seg_overlap(a, b, c, d):
    """Collinear overlapping segments (measure zero, but must be reported)."""
    if not (cross3(a, b, c).is_zero() and cross3(a, b, d).is_zero()):
        return False
    def between(p, q, r):
        return (p.x - q.x) * (r.x - q.x) + (p.y - q.y) * (r.y - q.y) <= ZERO
    return between(c, a, b) or between(d, a, b) or between(a, c, d) or between(b, c, d)


def point_in_poly(p, poly):
    """Exact winding number != 0."""
    w = 0
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        if a.y <= p.y:
            if b.y > p.y and cross3(a, b, p).sign() > 0:
                w += 1
        else:
            if b.y <= p.y and cross3(a, b, p).sign() < 0:
                w -= 1
    return w != 0


def interior_point(poly):
    """A point strictly inside a simple polygon, found exactly."""
    n = len(poly)
    # try edge midpoints nudged toward the vertex-average centroid
    cx = sum((p.x for p in poly), ZERO) / Q3(n)
    cy = sum((p.y for p in poly), ZERO) / Q3(n)
    cand = Pt(cx, cy)
    if point_in_poly(cand, poly):
        return cand
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            a, b = poly[i], poly[j]
            m = Pt((a.x + b.x) / Q3(2), (a.y + b.y) / Q3(2))
            if point_in_poly(m, poly):
                return m
    raise RuntimeError("no interior point found")
