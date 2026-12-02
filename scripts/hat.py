"""Port of isohedral/hatviz substitution rule to exact arithmetic.

Source (read-only, authoritative): github.com/isohedral/hatviz  hat.js + geometry.js
  - hat_outline / H_outline / T_outline / P_outline / F_outline  (geometry data)
  - constructPatch: 29 placement rules
  - constructMetatiles: regrouping into the next metatile level
Nothing here is transcribed by hand from a PDF: the constants below are the
same literal arrays that the reference implementation uses.
"""
from fractions import Fraction as F

from q3 import (IDENT, HR3, ONE, Q3, ZERO, Pt, hexPt, intersect, matchTwo, mul,
                pt, rot_k, rotAbout, transPt, ttrans)

HALF = Q3(F(1, 2))


class Meta:
    def __init__(self, shape, label, width=2):
        self.shape = shape
        self.label = label
        self.width = width
        self.children = []          # list of (T, geom)

    def add(self, T, geom):
        self.children.append((T, geom))

    def child(self, n, i):
        T, g = self.children[n]
        return transPt(T, g.shape[i])


def hat_outline():
    return [hexPt(0, 0), hexPt(-1, -1), hexPt(0, -2), hexPt(2, -2),
            hexPt(2, -1), hexPt(4, -2), hexPt(5, -1), hexPt(4, 0),
            hexPt(3, 0), hexPt(2, 2), hexPt(0, 3), hexPt(0, 2),
            hexPt(-1, 2)]


HAT = hat_outline()


def base_metatiles():
    """H_init, T_init, P_init, F_init exactly as in hat.js."""
    HAT_M = Meta(HAT, "hat")
    H_out = [pt(0, 0), pt(4, 0), pt(F(9, 2), HR3),
             pt(F(5, 2), Q3(0, F(5, 2))), pt(F(3, 2), Q3(0, F(5, 2))),
             pt(F(-1, 2), HR3)]
    H = Meta(H_out, "H")
    H.add(matchTwo(HAT[5], HAT[7], H_out[5], H_out[0]), HAT_M)
    H.add(matchTwo(HAT[9], HAT[11], H_out[1], H_out[2]), HAT_M)
    H.add(matchTwo(HAT[5], HAT[7], H_out[3], H_out[4]), HAT_M)
    H.add(mul(ttrans(Q3(F(5, 2)), HR3),
              mul((Q3(F(-1, 2)), Q3(0, F(-1, 2)), ZERO,
                   Q3(0, F(1, 2)), Q3(F(-1, 2)), ZERO),
                  (HALF, ZERO, ZERO, ZERO, Q3(F(-1, 2)), ZERO))), Meta(HAT, "H1"))

    T_out = [pt(0, 0), pt(3, 0), pt(Q3(F(3, 2)), Q3(0, F(3, 2)))]
    T = Meta(T_out, "T")
    T.add((HALF, ZERO, HALF, ZERO, HALF, HR3), HAT_M)

    P_out = [pt(0, 0), pt(4, 0), pt(3, Q3(2) * HR3), pt(-1, Q3(2) * HR3)]
    P = Meta(P_out, "P")
    P.add((HALF, ZERO, Q3(F(3, 2)), ZERO, HALF, HR3), HAT_M)
    P.add(mul(ttrans(ZERO, Q3(2) * HR3),
              mul((HALF, HR3, ZERO, -HR3, HALF, ZERO),
                  (HALF, ZERO, ZERO, ZERO, HALF, ZERO))), HAT_M)

    F_out = [pt(0, 0), pt(3, 0), pt(Q3(F(7, 2)), HR3), pt(3, Q3(2) * HR3),
             pt(-1, Q3(2) * HR3)]
    Fa = Meta(F_out, "F")
    Fa.add((HALF, ZERO, Q3(F(3, 2)), ZERO, HALF, HR3), HAT_M)
    Fa.add(mul(ttrans(ZERO, Q3(2) * HR3),
               mul((HALF, HR3, ZERO, -HR3, HALF, ZERO),
                   (HALF, ZERO, ZERO, ZERO, HALF, ZERO))), HAT_M)
    return H, T, P, Fa


RULES = [
    ['H'],
    [0, 0, 'P', 2],
    [1, 0, 'H', 2],
    [2, 0, 'P', 2],
    [3, 0, 'H', 2],
    [4, 4, 'P', 2],
    [0, 4, 'F', 3],
    [2, 4, 'F', 3],
    [4, 1, 3, 2, 'F', 0],
    [8, 3, 'H', 0],
    [9, 2, 'P', 0],
    [10, 2, 'H', 0],
    [11, 4, 'P', 2],
    [12, 0, 'H', 2],
    [13, 0, 'F', 3],
    [14, 2, 'F', 1],
    [15, 3, 'H', 4],
    [8, 2, 'F', 1],
    [17, 3, 'H', 0],
    [18, 2, 'P', 0],
    [19, 2, 'H', 2],
    [20, 4, 'F', 3],
    [20, 0, 'P', 2],
    [22, 0, 'H', 2],
    [23, 4, 'F', 3],
    [23, 0, 'F', 3],
    [16, 0, 'P', 2],
    [9, 4, 0, 2, 'T', 2],
    [4, 0, 'F', 3],
]


def construct_patch(H, T, P, Fa):
    shapes = {'H': H, 'T': T, 'P': P, 'F': Fa}
    ret = Meta([], "patch", H.width)
    for r in RULES:
        if len(r) == 1:
            ret.add(IDENT, shapes[r[0]])
        elif len(r) == 4:
            poly = ret.children[r[0]][1].shape
            Tm = ret.children[r[0]][0]
            Pp = transPt(Tm, poly[(r[1] + 1) % len(poly)])
            Qp = transPt(Tm, poly[r[1]])
            nshp = shapes[r[2]]
            npoly = nshp.shape
            ret.add(matchTwo(npoly[r[3]], npoly[(r[3] + 1) % len(npoly)], Pp, Qp), nshp)
        else:
            chP, chQ = ret.children[r[0]], ret.children[r[2]]
            Pp = transPt(chQ[0], chQ[1].shape[r[3]])
            Qp = transPt(chP[0], chP[1].shape[r[1]])
            nshp = shapes[r[4]]
            npoly = nshp.shape
            ret.add(matchTwo(npoly[r[5]], npoly[(r[5] + 1) % len(npoly)], Pp, Qp), nshp)
    return ret


def construct_metatiles(patch):
    bps1 = patch.child(8, 2)
    bps2 = patch.child(21, 2)
    rbps = transPt(rotAbout(bps1, -2), bps2)

    p72 = patch.child(7, 2)
    p252 = patch.child(25, 2)

    llc = intersect(bps1, rbps, patch.child(6, 2), p72)
    w = patch.child(6, 2) - llc

    h_out = [llc, bps1]
    w = transPt(rot_k(-1), w)
    h_out.append(h_out[1] + w)
    h_out.append(patch.child(14, 2))
    w = transPt(rot_k(-1), w)
    h_out.append(h_out[3] - w)
    h_out.append(patch.child(6, 2))

    Hn = Meta(h_out, "H", patch.width * 2)
    for ch in [0, 9, 16, 27, 26, 6, 1, 8, 10, 15]:
        T, g = patch.children[ch]
        Hn.add(T, g)

    p_out = [p72, p72 + (bps1 - llc), bps1, llc]
    Pn = Meta(p_out, "P", patch.width * 2)
    for ch in [7, 2, 3, 4, 28]:
        T, g = patch.children[ch]
        Pn.add(T, g)

    f_out = [bps2, patch.child(24, 2), patch.child(25, 0), p252,
             p252 + (llc - bps1)]
    Fn = Meta(f_out, "F", patch.width * 2)
    for ch in [21, 20, 22, 23, 24, 25]:
        T, g = patch.children[ch]
        Fn.add(T, g)

    AAA = h_out[2]
    BBB = h_out[1] + (h_out[4] - h_out[5])
    CCC = transPt(rotAbout(BBB, -1), AAA)
    Tn = Meta([BBB, CCC, AAA], "T", patch.width * 2)
    T, g = patch.children[11]
    Tn.add(T, g)

    return [Hn, Tn, Pn, Fn]


def substitution():
    """One metatile substitution step: returns [(parent, [child polys])]."""
    H, T, P, Fa = base_metatiles()
    patch = construct_patch(H, T, P, Fa)
    news = construct_metatiles(patch)
    out = []
    for m in news:
        kids = []
        for T_, g in m.children:
            kids.append([transPt(T_, v) for v in g.shape])
        out.append((m.label, m.shape, kids))
    return out, patch
