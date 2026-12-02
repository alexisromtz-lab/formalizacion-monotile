import sys
from q3 import ZERO, ONE, area2, point_in_poly, seg_proper_cross, interior_point, transPt
from hat import base_metatiles, construct_patch, HAT

def edges(p):
    n=len(p); return [(p[i], p[(i+1)%n]) for i in range(n)]

H,T,P,F = base_metatiles()
patch = construct_patch(H,T,P,F)
tiles=[]
for Tr,g in patch.children:
    tiles.append((g.label,[transPt(Tr,v) for v in g.shape]))

print("tiles:", len(tiles), "types:", {k:sum(1 for l,_ in tiles if l==k) for k in set(l for l,_ in tiles)})
ahat = area2(HAT)
print("area2(hat) =", ahat, " = ", float(ahat))
probs=[]
for i,(lab,poly) in enumerate(tiles):
    a=area2(poly)
    if a.sign()<=0: probs.append(f"tile{i}({lab}) area<=0 {a}")
    if (a-ahat).sign()!=0: probs.append(f"tile{i}({lab}) area {a} != hat {ahat}")
n=len(tiles)
cross=0
for i in range(n):
    for j in range(i+1,n):
        if any(seg_proper_cross(a,b,c,d) for (a,b) in edges(tiles[i][1]) for (c,d) in edges(tiles[j][1])):
            cross+=1; probs.append(f"tiles {i},{j} cross")
print("crossing pairs:", cross)
pts=[interior_point(p) for _,p in tiles]
for i in range(n):
    for j in range(n):
        if i!=j and point_in_poly(pts[i],tiles[j][1]): probs.append(f"tile{i} nested in {j}")
print("problems:", len(probs))
for p in probs[:10]: print("  -",p)
sys.exit(0 if not probs else 1)
