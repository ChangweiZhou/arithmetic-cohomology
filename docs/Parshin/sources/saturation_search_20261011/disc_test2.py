import numpy as np
from disc_num2 import mons, disc
def poly_to_vec(expr_coeffs): return np.array([expr_coeffs.get(m,0) for m in mons],complex)
import sympy as sp
X,Y,Z=sp.symbols('X Y Z')
def vec(e):
    P=sp.Poly(sp.expand(e),X,Y,Z); return np.array([complex(P.coeff_monomial(X**i*Y**j*Z**k)) for (i,j,k) in mons])
q2=vec((X*Z-Y**2)**2); f0=vec((X**2+2*Z**2)*(X**2-8*X*Z-2*Z**2))
# random projective change to avoid special coordinates
A=np.array([[1,0.3,0.2],[0.1,1,0.4],[0.25,-0.2,1]])
Xs,Ys,Zs=sp.symbols('Xs Ys Zs')
def tr(e):
    sub={X:A[0,0]*X+A[0,1]*Y+A[0,2]*Z,Y:A[1,0]*X+A[1,1]*Y+A[1,2]*Z,Z:A[2,0]*X+A[2,1]*Y+A[2,2]*Z}
    return vec(sp.expand(e.subs(sub,simultaneous=True)))
q2=tr((X*Z-Y**2)**2); f0=tr((X**2+2*Z**2)*(X**2-8*X*Z-2*Z**2))
D=lambda s: disc(q2-s*f0)
def wind(c,r,n=400):
    th=2*np.pi*np.arange(n+1)/n; v=np.array([D(c+r*np.exp(1j*t)) for t in th])
    return np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi)
s0=1/np.sqrt(432)
print("around s=0:",round(wind(0,0.01),3)," around 1/sqrt432:",round(wind(s0,0.005),3)," around -1/sqrt432:",round(wind(-s0,0.005),3)," big circle r=5:",round(wind(0,5),3))
