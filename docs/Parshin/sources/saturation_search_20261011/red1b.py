# Reduced step 1: structured q1..q4 (b = q1^2-q2^2+k3 q3^2+k4 q4^2 is four lines through (0:0:1)),
# find q5 with q5^2 in span(q1^2..q4^2).  Unknowns complex; gauge fixed.
import numpy as np, sys
from scipy.optimize import least_squares
mons=[(i,j,4-i-j) for i in range(5) for j in range(5-i)]
cm=[(2,0,0),(1,1,0),(0,2,0),(1,0,1),(0,1,1),(0,0,2)]
def mul(a,b):  # dict products
    out={}
    for ma,ca in a.items():
        for mb,cb in b.items():
            m=(ma[0]+mb[0],ma[1]+mb[1],ma[2]+mb[2]); out[m]=out.get(m,0)+ca*cb
    return out
def add(*ds):
    out={}
    for c,d in ds:
        for m,v in d.items(): out[m]=out.get(m,0)+c*v
    return out
def lin(a,b): return {(1,0,0):a,(0,1,0):b}
Zl={(0,0,1):1}; Z2={(0,0,2):1}
def conics(p):
    k3,k4,a1,a2,c1,c2,e1,e2,g1,g2,r20,r21,r22=p
    lam,l3,l4,rho=lin(a1,a2),lin(c1,c2),lin(e1,e2),lin(g1,g2)
    r2={(2,0,0):r20,(1,1,0):r21,(0,2,0):r22}
    r1=add((1,r2),(-k3/2,mul(l3,l3)),(-k4/2,mul(l4,l4)))
    q1=add((1,r1),(1,mul(Zl,lam)),(1,Z2)); q2=add((1,r2),(1,mul(Zl,lam)),(1,Z2))
    h=add((0.5,lam),(1,Zl))
    q3=add((1,mul(l3,h)),(k4,mul(l4,rho))); q4=add((1,mul(l4,h)),(-k3,mul(l3,rho)))
    return [q1,q2,q3,q4],k3,k4
def vec(d): return np.array([d.get(m,0) for m in mons],complex)
def sqv(q): return vec(mul(q,q))
def unpack(zr):
    z=zr[:len(zr)//2]+1j*zr[len(zr)//2:]
    return z[:13],z[13:17],z[17:23],z[23]
def res(zr):
    p,xc,q5,v=unpack(zr)
    qs,k3,k4=conics(p)
    V=sum(xc[i]*sqv(qs[i]) for i in range(4))
    q5d={m:q5[i] for i,m in enumerate(cm)}
    r=list(V-sqv(q5d))
    # gauge: GL2(x,y) + z-shift + scale  -> fix a few coordinates
    r+=[p[2]-1,p[3]-0.3,p[4]-0.7,p[5]+0.2,p[8]-0.5,q5[5]-1,p[0]-1.7,p[6]-0.9]
    r.append(v*(xc[2]*k4-xc[3]*k3)*np.prod(xc)*(xc[0]+xc[1])-1)
    # non-degeneracy: q5 not proportional to any q_i, xc all nonzero
    r=np.array(r); return np.concatenate([r.real,r.imag])
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
for trial in range(30):
    sol=least_squares(res,rng.normal(size=48),method='lm',xtol=1e-15,ftol=1e-15,max_nfev=4000)
    n=np.linalg.norm(sol.fun)
    p,xc,q5,v=unpack(sol.x)
    print("trial",trial,"res %.2e"%n," |x_i|",np.round(abs(xc),3),flush=True)
    if n<1e-10: np.save('red1b_%d.npy'%trial,sol.x)
