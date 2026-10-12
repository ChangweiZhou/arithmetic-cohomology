"""Exploratory genus-three delta via de Jong, arXiv:1911.01087 Theorem A.

Frobenius' section is the null vector of the value/Hessian jets of the eight
second-order theta functions, normalized at a nonzero two-torsion point by
the absolute reduced value (product of sixteen even theta constants).
Quadrature convergence is diagnostic; it is not a rigorous error enclosure.
"""
import itertools
import numpy as np


def reduce_tau(tau):
    tau=np.array(tau,complex)
    for repeat in range(30):
        olddet=np.linalg.det(tau.imag)
        # Three-dimensional LLL of the real imaginary-part Gram form.
        basis=np.eye(3,dtype=int);Y=tau.imag
        for it in range(100):
            changed=False
            for j in range(1,3):
                for k in range(j-1,-1,-1):
                    n=int(np.rint((basis[:,k]@Y@basis[:,j])/(basis[:,k]@Y@basis[:,k])))
                    if n:basis[:,j]-=n*basis[:,k];changed=True
                if basis[:,j]@Y@basis[:,j] < .75*(basis[:,j-1]@Y@basis[:,j-1]):
                    basis[:,[j-1,j]]=basis[:,[j,j-1]];changed=True
            if not changed:break
        tau=basis.T@tau@basis;tau-=np.rint(tau.real)
        idx=next((j for j in range(3) if abs(tau[j,j])<.999999),None)
        if idx is not None:
            pivot=tau[idx,idx];v=tau[:,idx].copy();new=tau-np.outer(v,v)/pivot
            new[idx,:]=v/pivot;new[:,idx]=v/pivot;new[idx,idx]=-1/pivot;tau=new
        elif abs(np.linalg.det(tau))<.999999:tau=-np.linalg.inv(tau)
        elif np.linalg.det(tau.imag)<=olddet*(1+1e-10):break
    return (tau+tau.T)/2


def points(n,shift):
    def radical_inverse(count,base):
        values=np.zeros(count);index=np.arange(1,count+1);f=1/base
        while np.any(index):values+=(index%base)*f;index//=base;f/=base
        return values
    pts=np.column_stack([radical_inverse(n,b) for b in [2,3,5,7,11,13]])
    return (pts+shift)%1-.5


def delta(tau,n=2048,shift=None,cutoff=11):
    tau=reduce_tau(tau);Y=tau.imag;det=float(np.linalg.det(Y))
    if shift is None:shift=np.mod(np.sqrt(np.arange(2,8)),1)
    chars=list(itertools.product([0,1],repeat=6))
    even=[a for a in chars if sum(a[j]*a[j+3] for j in range(3))%2==0]
    grid=np.array(list(itertools.product(range(-cutoff,cutoff+1),repeat=3)),float)
    # Keep the theta ellipsoid plus the fundamental parallelepiped margin.
    energy=np.einsum('ni,ij,nj->n',grid,Y,grid)
    grid=grid[energy<80+3*np.max(np.linalg.eigvalsh(Y))]
    def theta_constant(a):
        m=grid+np.array(a[:3])/2
        return np.sum(np.exp(np.pi*1j*np.einsum('ni,ij,nj->n',m,tau,m)+
                             np.pi*1j*(m@np.array(a[3:]))))
    constants={a:theta_constant(a) for a in even}
    mgrid=np.array(list(itertools.product(range(-cutoff,cutoff+1),repeat=3)),int)
    energy=np.einsum('ni,ij,nj->n',mgrid,Y,mgrid)
    mgrid=mgrid[energy<100+12*np.max(np.linalg.eigvalsh(Y))]
    weights=np.exp(np.pi*1j/2*np.einsum('ni,ij,nj->n',mgrid,tau,mgrid))
    labels=(mgrid[:,0]%2)*4+(mgrid[:,1]%2)*2+(mgrid[:,2]%2)
    jets=np.empty((7,8),complex)
    for label in range(8):
        mask=labels==label;mm=mgrid[mask];ww=weights[mask]
        jets[0,label]=ww.sum()
        for j,(a,b) in enumerate([(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]):
            jets[j+1,label]=np.sum(ww*mm[:,a]*mm[:,b])
    _,_,vh=np.linalg.svd(jets);coeff=vh[-1].conjugate()
    jet_residual=float(max(abs(jets@coeff)))
    # Pure real half-periods have |eta_a^2|=1 and avoid exponential scaling.
    normalizations=[]
    for aa in itertools.product([0,1],repeat=3):
        if not any(aa):continue
        a=(0,0,0)+aa
        product=1+0j
        for b in even:
            c=tuple((a[j]+b[j])%2 for j in range(6))
            if sum(c[j]*c[j+3] for j in range(3))%2:product*=constants[b]
        value=np.sum(weights*coeff[labels]*np.exp(np.pi*1j*(mgrid@np.array(aa))))
        normalizations.append(abs(product/value))
    normalization=float(np.median(normalizations));coeff*=normalization
    normalization_spread=float(max(normalizations)/min(normalizations)-1)
    wp=weights*coeff[labels]
    wtheta=np.exp(np.pi*1j*np.einsum('ni,ij,nj->n',grid,tau,grid))
    sample=points(n,np.asarray(shift));logH=[];logK=[];l2H=[]
    for start in range(0,n,64):
        pts=sample[start:start+64];xx,yy=pts[:,:3],pts[:,3:];zz=xx+yy@tau.T
        gaussian=np.pi*np.einsum('ni,ij,nj->n',yy,Y,yy)
        th=np.exp(2*np.pi*1j*(zz@grid.T))@wtheta
        ph=np.exp(2*np.pi*1j*(zz@mgrid.T))@wp
        lh=np.log(abs(th))+.25*np.log(det)-gaussian
        lk=np.log(abs(ph))+4*np.log(det)-2*gaussian
        logH.extend(lh.tolist());logK.extend(lk.tolist());l2H.extend(np.exp(2*lh).tolist())
    H,K=float(np.mean(logH)),float(np.mean(logK))
    value=-4*K/3-8*H/3-24*np.log(2*np.pi)+16*np.log(2)
    return {'delta_estimate':float(value),'logH':H,'logK':K,'samples':n,
            'jet_residual':jet_residual,'normalization_spread':normalization_spread,
            'theta_L2_mean':float(np.mean(l2H)),'theta_L2_expected':2**(-1.5),
            'min_imag_eigenvalue':float(min(np.linalg.eigvalsh(Y))),
            'fourier_cutoff':cutoff,'rigorous_error_bound':None}
