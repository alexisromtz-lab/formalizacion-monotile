import sys
from q3 import ZERO, area2, point_in_poly, seg_proper_cross, interior_point, transPt, mul
from hat import base_metatiles, construct_patch, HAT

def edges(p):
    n=len(p); return [(p[i], p[(i+1)%n]) for i in range(n)]

H,T,P,F = base_metatiles()
patch = construct_patch(H,T,P,F)
hats=[]
for Tr,g in patch.children:                     # g is a metatile
    for cT, cg in g.children:                   # its hat children
        total = mul(Tr, cT)
        hats.append((g.label, [transPt(total, v) for v in cg.shape]))

print("hats placed:", len(hats), "of types", {k:sum(1 for l,_ in hats if l==k) for k in ('H','T','P','F')})
ahat = area2(HAT)
bad=[h for h in hats if area2(h[1]).sign()==0]
print("degenerate:", len(bad))

def bbox(p):
    xs=[q.x for q in p]; ys=[q.y for q in p]
    return (min(xs),max(xs),min(ys),max(ys))
bb=[bbox(p) for _,p in hats]
def bbo(a,b):
    return not (a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2])

cand=[(i,j) for i in range(len(hats)) for j in range(i+1,len(hats)) if bbo(bb[i],bb[j])]
print("pairs with overlapping bbox:", len(cand))
cross=[]; 
for (i,j) in cand:
    if any(seg_proper_cross(a,b,c,d) for (a,b) in edges(hats[i][1]) for (c,d) in edges(hats[j][1])):
        cross.append((i,j))
print("proper crossings:", len(cross), cross[:8])
pts={i:interior_point(hats[i][1]) for (i,j) in cand} if cand else {}
nest=[(i,j) for (i,j) in cand if point_in_poly(pts[i],hats[j][1]) or point_in_poly(pts[j],hats[i][1])]
print("nested:", len(nest), nest[:8])
tot=sum((abs(area2(p).u)+abs(area2(p).v)*3**0.5 for _,p in hats))
print("total |area| ~", tot, " vs 77*A_hat ~", 77*(ahat.u+ahat.v*3**0.5))
sys.exit(0 if not cross and not nest else 1)
