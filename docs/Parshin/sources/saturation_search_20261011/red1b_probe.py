import numpy as np
exec(open('red1b.py').read().split("rng=np.random")[0])
rng=np.random.default_rng(7)
for trial in range(4):
    sol=least_squares(res,rng.normal(size=48),method='lm',xtol=1e-15,ftol=1e-15,max_nfev=4000)
    p,xc,q5,v=unpack(sol.x); qs,k3,k4=conics(p)
    print("res %.1e |v| %.1e  |x3*k4-x4*k3| %.2e  |x| %s"%(np.linalg.norm(sol.fun),abs(v),abs(xc[2]*k4-xc[3]*k3),np.round(abs(xc),3)),flush=True)
