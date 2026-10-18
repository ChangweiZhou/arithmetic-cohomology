import numpy as np, scipy.linalg as la
mons=[(i,j,4-i-j) for i in range(5) for j in range(5-i)]
def partials(F):
    out=[]
    for k in range(3):
        d={}
        for m,c in zip(mons,F):
            if m[k]>0:
                mm=list(m); mm[k]-=1; d[tuple(mm)]=d.get(tuple(mm),0)+c*m[k]
        out.append(d)
    return out
def ev(d,x,y,z): return sum(c*x**m[0]*y**m[1]*z**m[2] for m,c in d.items())
def sylv_coeffs(d):
    # d: cubic in x,y (z=1). returns array A[k][e] = coeff of y^(3-k) * x^e
    A=np.zeros((4,4),complex)
    for m,c in d.items(): A[3-m[1],m[0]]+=c
    return A
def common_zeros(fx,fy):
    A=sylv_coeffs(fx); B=sylv_coeffs(fy)
    S=np.zeros((4,6,6),complex)            # S(x)=sum_e x^e S[e]
    for e in range(4):
        for r in range(3): S[e,r,r:r+4]=A[:,e]
        for r in range(3): S[e,3+r,r:r+4]=B[:,e]
    n=6; L0=np.zeros((3*n,3*n),complex); L1=np.eye(3*n,dtype=complex)
    L0[:n,n:2*n]=np.eye(n); L0[n:2*n,2*n:]=np.eye(n)
    L0[2*n:,:n]=-S[0]; L0[2*n:,n:2*n]=-S[1]; L0[2*n:,2*n:]=-S[2]; L1[2*n:,2*n:]=S[3]
    w,vr=la.eig(L0,L1)
    pts=[]
    for k in range(len(w)):
        if not np.isfinite(w[k]) or abs(w[k])>1e8: continue
        x=w[k]; vv=vr[:n,k]                 # null vector of S(x): (y^5..y^0)
        if abs(vv[5])<1e-12: continue
        y=vv[4]/vv[5]
        pts.append((x,y))
    # keep the 9 points with smallest residual
    sc=lambda p: abs(ev(fx,p[0],p[1],1))+abs(ev(fy,p[0],p[1],1))
    pts=sorted(pts,key=sc)[:9]
    return pts
def binres(p,q):
    a=[p.get((3-i,i,0),0) for i in range(4)]; b=[q.get((3-i,i,0),0) for i in range(4)]
    S=np.zeros((6,6),complex)
    for r in range(3): S[r,r:r+4]=a
    for r in range(3): S[3+r,r:r+4]=b
    return np.linalg.det(S)
G=None
def disc(F):
    global G
    if G is None:
        rng=np.random.default_rng(99); G=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); G/=np.abs(np.linalg.det(G))**(1/3)
    # generic projective change of coordinates: F(G v)
    import itertools
    Fd={m:c for m,c in zip(mons,F)}
    # expand F(G v) by evaluating at sample points and solving for coefficients
    pts=np.random.default_rng(5).normal(size=(30,3))+0j
    vals=[sum(c*np.prod((G@p)**np.array(m)) for m,c in Fd.items()) for p in pts]
    Mx=np.array([[np.prod(p**np.array(m)) for m in mons] for p in pts])
    Fn=np.linalg.lstsq(Mx,np.array(vals),rcond=None)[0]
    Fn=Fn/np.max(np.abs(Fn))
    fx,fy,fz=partials(Fn)
    zs=common_zeros(fx,fy)
    return binres(fx,fy)**3*np.prod([ev(fz,x,y,1) for x,y in zs])
