import sys
from q3 import ZERO, area2, point_in_poly, seg_proper_cross, interior_point
from hat import base_metatiles, HAT
from q3 import transPt

def edges(p):
    n=len(p); return [(p[i], p[(i+1)%n]) for i in range(n)]

def check(label, parent, kids):
    probs=[]
    ap=area2(parent); ks=[area2(k) for k in kids]
    if any(k.sign()<=0 for k in ks): probs.append("child area<=0")
    if sum(ks,ZERO)!=ap: probs.append(f"area {sum(ks,ZERO)} != {ap}")
    for i in range(len(kids)):
        for (a,b) in edges(kids[i]):
            if any(seg_proper_cross(a,b,c,d) for (c,d) in edges(parent)):
                probs.append(f"kid{i} crosses boundary"); break
    for i in range(len(kids)):
        for j in range(i+1,len(kids)):
            if any(seg_proper_cross(a,b,c,d) for (a,b) in edges(kids[i]) for (c,d) in edges(kids[j])):
                probs.append(f"kids {i},{j} cross")
    pts=[interior_point(k) for k in kids]
    for i,p in enumerate(pts):
        if not point_in_poly(p,parent): probs.append(f"kid{i} outside parent")
    for i in range(len(kids)):
        for j in range(len(kids)):
            if i!=j and point_in_poly(pts[i],kids[j]): probs.append(f"kid{i} nested in {j}")
    print(f"[{'OK' if not probs else 'FAIL'}] {label}: kids={len(kids)} area={ap}")
    for p in probs[:6]: print("   -",p)
    return not probs

H,T,P,F = base_metatiles()
ok=0; tot=0
for m in (H,T,P,F):
    kids=[[transPt(Tr,v) for v in HAT] for Tr,g in m.children]
    tot+=1; ok+=check(m.label+("_init"), m.shape, kids)
print(f"\n{tot} metatiles, {ok} verified")
sys.exit(0 if ok==tot else 1)
