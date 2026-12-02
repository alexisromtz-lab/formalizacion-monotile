import sys, pickle
from q3 import area2, point_in_poly, interior_point, transPt, mul
from hat import base_metatiles, construct_patch, HAT
H,T,P,F = base_metatiles(); patch = construct_patch(H,T,P,F)
hats=[]
for Tr,g in patch.children:
    for cT, cg in g.children:
        hats.append([transPt(mul(Tr,cT), v) for v in cg.shape])
def bbox(p):
    xs=[q.x for q in p]; ys=[q.y for q in p]
    return (min(xs),max(xs),min(ys),max(ys))
bb=[bbox(p) for p in hats]
def bbo(a,b): return not (a[1]<b[0] or b[1]<a[0] or a[3]<b[2] or b[3]<a[2])
cand=[(i,j) for i in range(len(hats)) for j in range(i+1,len(hats)) if bbo(bb[i],bb[j])]
ip={i:interior_point(hats[i]) for i in range(len(hats))}
nest=[(i,j) for (i,j) in cand if point_in_poly(ip[i],hats[j]) or point_in_poly(ip[j],hats[i])]
print("nested pairs:", len(nest), nest[:6])
tot=sum(abs(area2(p).u)+abs(area2(p).v)*3**0.5 for p in hats)
ah=area2(HAT); print("sum|area| ~ %.6f  vs 77*A_hat ~ %.6f" % (tot, 77*(ah.u+ah.v*3**0.5)))
# signed sum should be a net value; report chirality split
pos=sum(1 for p in hats if area2(p).sign()>0); print("chirality: pos=%d neg=%d" % (pos, len(hats)-pos))
