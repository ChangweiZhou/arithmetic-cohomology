exec(open('lp.py').read().split("keys=list(T)")[0])
from itertools import product
keys=list(T); viol=[]
for d in range(1,9):
    B=27*d; P=15*d+3
    rng={'H':range(0,B//14+1),'H2':range(0,B//28+1),'X1':range(0,4),'X2':range(0,3),'C':range(0,30),'E6':range(0,4),'A4':range(0,4),'N':range(0,3)}
    for n in product(*[rng[k] for k in keys]):
        nd=dict(zip(keys,n))
        if sum(nd[k]*T[k][0] for k in keys)!=B or sum(nd[k]*T[k][1] for k in keys)>P: continue
        Hb=sum(nd[k]*T[k][3] for k in keys); d0=sum(nd[k]*T[k][4] for k in keys); k=-2+sum(nd[k]*T[k][2] for k in keys)
        if Hb-2*d0>0 and (k<=0 or (Hb-2*d0)/(3*k)>1): viol.append((d,{x:v for x,v in nd.items() if v}))
print(len(viol),"signatures pass the parameter count but violate Miyaoka-Yau; first ones:")
for v in viol[:8]: print(v)
