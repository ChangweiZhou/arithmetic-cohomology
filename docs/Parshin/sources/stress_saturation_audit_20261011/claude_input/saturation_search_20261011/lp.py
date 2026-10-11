# Saturation bookkeeping for degree-d rational families of plane quartics over P^1_s.
# member type: (disc budget, conditions on the curve, genuine orbifold cost, Hbar contribution, delta0)
from fractions import Fraction as F
from itertools import product
T={'H' :(14,8 ,F(1,2),F(1,2),0),   # transverse double conic (hyperelliptic, Torelli e=2)
   'H2':(28,17,F(0)  ,F(1)  ,0),   # double conic with second-order contact (e=1)
   'X1':(9 ,7 ,F(3,4),0,0),        # four concurrent lines, transverse (smooth V^4=f limit, e=4)
   'X2':(18,10,F(1,2),0,0),
   'C' :(2 ,1 ,F(5,6),0,0),        # ordinary cusp (elliptic tail, e=6)
   'E6':(6 ,5 ,F(11,12),0,0),      # y^3=x^4 (smooth Picard limit, e=12)
   'A4':(4 ,3 ,F(9,10),0,0),
   'N' :(1 ,0 ,F(0)  ,0,1)}        # node
keys=list(T); best=[]
for d in range(1,11):
    B=27*d; P=15*d+3          # conditions allowed up to PGL3 (orbit dim 8)
    rng={'H':range(0,B//14+1),'H2':range(0,B//28+1),'X1':range(0,4),'X2':range(0,3),'C':range(0,30),
         'E6':range(0,4),'A4':range(0,4),'N':range(0,3)}
    for n in product(*[rng[k] for k in keys]):
        nd=dict(zip(keys,n))
        if sum(nd[k]*T[k][0] for k in keys)!=B: continue
        if sum(nd[k]*T[k][1] for k in keys)>P: continue
        Hb=sum(nd[k]*T[k][3] for k in keys); d0=sum(nd[k]*T[k][4] for k in keys)
        k=-2+sum(nd[k]*T[k][2] for k in keys)
        if k<=0 or Hb-2*d0<=0: continue
        mu=(Hb-2*d0)/(3*k)
        if mu>1: continue                       # Miyaoka-Yau
        rho=(2*d0+F(9,4)*k)/Hb
        best.append((float(mu),d,{x:v for x,v in nd.items() if v},float(rho),sum(nd[k]*T[k][1] for k in keys),P))
best.sort(key=lambda r:-r[0])
seen=set()
for r in best:
    key=(r[1],tuple(sorted(r[2].items())))
    if key in seen: continue
    seen.add(key); print(f"mu={r[0]:.3f} rho3*={r[3]:.3f} d={r[1]} {r[2]} cond={r[4]}/{r[5]}")
    if len(seen)>=14: break
