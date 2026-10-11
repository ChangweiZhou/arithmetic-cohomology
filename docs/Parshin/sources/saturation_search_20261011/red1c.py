import numpy as np, sys
from scipy.optimize import least_squares
exec(open('red1.py').read().split("def unpack")[0].split("from scipy")[0])
exec("from scipy.optimize import least_squares")
src=open('red1.py').read()
exec(src[src.index("mons="):src.index("def unpack")])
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
    b=sum(beta[i]*sqv(qs[i]) for i in range(4))
    a4,a3,a2,a1,a0=[b[mons.index((4-i,i,0))] for i in range(5)]
    I=12*a4*a0-3*a3*a1+a2*a2; J=72*a4*a2*a0+9*a3*a2*a1-27*a4*a1*a1-27*a0*a3*a3-2*a2**3
    r.append(v*P*(4*I**3-J**2)-1)
    r=np.array(r); return np.concatenate([r.real,r.imag])
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]))
    for trial in range(int(sys.argv[2])):
        sol=least_squares(res,rng.normal(size=60)*0.7,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=20000)
        n=np.linalg.norm(sol.fun); p,w,xc,q5,v=unpack(sol.x)
        print("trial",trial,"res %.2e |v| %.1e"%(n,abs(v)),flush=True)
        if n<1e-10: np.save('red1c_%s_%d.npy'%(sys.argv[1],trial),sol.x)
