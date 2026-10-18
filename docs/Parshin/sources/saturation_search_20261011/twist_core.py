import numpy as np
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
def rotate(qs,k3,k4,w):
    K=np.diag([1,-1,k3,k4]).astype(complex)
    W=np.zeros((4,4),complex); idx=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    for (i,j),val in zip(idx,w): W[i,j]=val; W[j,i]=-val
    import scipy.linalg as _la
    A=_la.expm(np.linalg.solve(K,W))       # A^T K A = K
    V=[vec(mul(q,{(0,0,0):1})) for q in qs] # conic coefficient vectors in quartic basis? use dict combos instead
    out=[]
    for i in range(4):
        d={}
        for j in range(4):
            for m,c in qs[j].items(): d[m]=d.get(m,0)+A[i,j]*c
        out.append(d)
    return out,np.array([1,-1,k3,k4],complex)
def unpack(zr):
    z=zr[:len(zr)//2]+1j*zr[len(zr)//2:]
    return z[:13],z[13:19],z[19:23],z[23:29],z[29]
def res(zr):
    p,w,xc,q5,v=unpack(zr)
    qs,k3,k4=conics(p); qs,beta=rotate(qs,k3,k4,w)
    V=sum(xc[i]*sqv(qs[i]) for i in range(4))
    r=list(V-sqv({m:q5[i] for i,m in enumerate(cm)}))
    r+=[p[2]-1,p[3]-0.3,p[4]-0.7,p[5]+0.2,p[8]-0.5,q5[5]-1,p[0]-1.7]
    P=np.prod(xc)
    for i in range(4):
        for j in range(i+1,4): P*=(xc[i]*beta[j]-xc[j]*beta[i])
    r.append(v*P-1)
    r=np.array(r); return np.concatenate([r.real,r.imag])

def family(zr):
    p,w,xc,q5,v=unpack(zr); qs,k3,k4=conics(p); qs,beta=rotate(qs,k3,k4,w)
    Q=[sqv(q) for q in qs]
    F=lambda t: sum(xc[i]*beta[i]*Q[i]*np.prod([beta[j]*t+xc[j] for j in range(4) if j!=i]) for i in range(4))
    special={'b(X9)':0}
    for i in range(4): special['q%d^2'%(i+1)]=-xc[i]/beta[i]
    return F,special,qs,q5
