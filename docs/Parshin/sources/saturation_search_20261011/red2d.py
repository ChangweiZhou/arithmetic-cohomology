import numpy as np, sys
from twist_core import *
from disc_num2 import disc
zr=np.load(sys.argv[1]); F,S,qr,q5=family(zr)
f0=F(0); print('F(0) z-part rel %.1e'%(np.linalg.norm([f0[k] for k,m in enumerate(mons) if m[2]>0])/np.linalg.norm(f0)),flush=True)
D=lambda t: disc(F(t))
def wind(c,r,n=600):
    th=2*np.pi*np.arange(n+1)/n; v=np.array([D(c+r*np.exp(1j*t)) for t in th])
    return np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi)
mind=min(abs(a-b) for a in S.values() for b in S.values() if abs(a-b)>0)
tot=0
for k,s in S.items():
    w=wind(s,min(0.1,mind/3)); tot+=w; print(f"{k:7} t={np.round(s,4)} winding={w:.2f}",flush=True)
R=6*max(abs(s) for s in S.values())+2
print("sum local %.2f ; big circle winding %.2f (expect 67 = 4*14+9+2)"%(tot,wind(0,R,n=4000)),flush=True)
