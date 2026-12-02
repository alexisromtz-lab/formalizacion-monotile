"""Verify the metatile substitution exactly, then emit the Lean certificate."""
import sys
from fractions import Fraction as F

from q3 import (Pt, Q3, ZERO, area2, interior_point, point_in_poly,
                seg_proper_cross)
from hat import substitution


def edges(poly):
    n = len(poly)
    return [(poly[i], poly[(i + 1) % n]) for i in range(n)]


def check_metatile(label, parent, kids):
    rep = {"label": label, "n_children": len(kids), "problems": []}

    a_par = area2(parent)
    a_kid = [area2(k) for k in kids]
    rep["area_parent"] = a_par
    rep["area_sum"] = sum(a_kid, ZERO)

    for i, a in enumerate(a_kid):
        if a.sign() <= 0:
            rep["problems"].append(f"child {i} non-positive area {a}")

    if rep["area_sum"] != a_par:
        rep["problems"].append(f"area mismatch: {rep['area_sum']} vs {a_par}")

    # no proper crossing between any two child boundaries, nor child vs parent
    pe = edges(parent)
    for i in range(len(kids)):
        for (a, b) in edges(kids[i]):
            for (c, d) in pe:
                if seg_proper_cross(a, b, c, d):
                    rep["problems"].append(f"child {i} edge crosses parent boundary")
                    break
    for i in range(len(kids)):
        for j in range(i + 1, len(kids)):
            hit = False
            for (a, b) in edges(kids[i]):
                for (c, d) in edges(kids[j]):
                    if seg_proper_cross(a, b, c, d):
                        hit = True
                        break
                if hit:
                    break
            if hit:
                rep["problems"].append(f"children {i},{j} cross")

    # typing: each child has an interior point inside the parent
    pts = [interior_point(k) for k in kids]
    for i, p in enumerate(pts):
        if not point_in_poly(p, parent):
            rep["problems"].append(f"child {i} lies outside parent")

    # no nesting: no child's interior point inside another child
    for i in range(len(kids)):
        for j in range(len(kids)):
            if i != j and point_in_poly(pts[i], kids[j]):
                rep["problems"].append(f"child {i} nested in child {j}")

    return rep


def main():
    subs, patch = substitution()
    print(f"patch metatiles placed: {len(patch.children)}")
    total = len(patch.children)
    ok = 0
    worst = None
    for label, parent, kids in subs:
        rep = check_metatile(label, parent, kids)
        status = "OK" if not rep["problems"] else "FAIL"
        print(f"\n[{status}] metatile {label}: {rep['n_children']} children, "
              f"area={rep['area_parent']}, sum={rep['area_sum']}")
        for p in rep["problems"][:6]:
            print("   -", p)
        if not rep["problems"]:
            ok += 1
        worst = rep
    print(f"\nmetatiles verified: {ok}/{len(subs)}")
    return 0 if ok == len(subs) else 1


if __name__ == "__main__":
    sys.exit(main())
