import cypari2, math, sys, json, sympy
from fractions import Fraction as Fr
pari=cypari2.Pari(); pari.allocatemem(4*10**9); pari.default("factor_add_primes",0)
cc=int(sys.argv[1]); a0=Fr(sys.argv[2]); NMAX=int(sys.argv[3])
A=cc*432
qa,qb,qc,qd,qe=[A,4*A*a0,6*A*a0**2,4*A*a0**3,A*a0**4-cc]
sq=sympy.sqrt(sympy.Rational(qe.numerator,qe.denominator)); s=Fr(int(sympy.fraction(sq)[0]),int(sympy.fraction(sq)[1]))
a1=qd/s; a2=qc-qd**2/(4*s**2); a3=2*s*qb; a4=-4*s**2*qa; a6=a2*a4
fw=lambda x,y:((2*s*(y+s)+qd*x)/x**2,(4*s**2*(y+s)+2*s*(qd*x+qc*x**2)-qd**2*x**2/(2*s))/x**3)
def bw(u,v):
    x=(2*s*(u+qc)-qd**2/(2*s))/v; return x,-s+x*(u*x-qd)/(2*s)
E=pari.ellinit([str(t) for t in (a1,a2,a3,a4,a6)])
Q=pari([str(t) for t in fw(-2*a0,s)])
bad=set([2,3]+[int(p) for p in sympy.factorint(abs(cc))])
def strip(z):
    for p in bad:
        while z%p==0: z//=p
    return z
w6=lambda k:[0,5/6,2/3,1/2,2/3,5/6][k%6]
rows=[]
for n in range(2,NMAX+1):
    R=pari.ellmul(E,Q,n)
    if len(R)==1: continue
    x,y=bw(Fr(str(R[0])),Fr(str(R[1]))); a=x+a0
    assert cc*(432*a**4-1)==y**2
    U,V=abs(a.numerator),a.denominator; P=432*U**4-V**4
    w=int(sympy.sqrt(abs(P)//abs(cc))); assert w*w*abs(cc)==abs(P)
    J=math.log(U)                                   # finite contact; archimedean part reported separately
    arch=-math.log(abs(432*float(a)**4-1)) if abs(a)<10 else 0.0   # proximity to real cusp (helps the target)
    wv=strip(w); Sup=(2/3)*math.log(wv) if wv>1 else 0.0
    Sexact=None
    if wv>1 and math.log10(wv)<60:
        fz=pari.factor(wv); Sexact=sum(w6(2*int(e))*math.log(int(p)) for p,e in zip(fz[0],fz[1]))
    vv=strip(V); Iinf=0.0
    if vv>1:
        fz=pari.factor(vv) if math.log10(vv)<60 else None
        Iinf=0.5*sum(math.log(int(p)) for p,e in zip(fz[0],fz[1]) if int(e)%2) if fz is not None else 0.5*math.log(vv)
    S=Sexact if Sexact is not None else Sup
    rows.append(dict(n=n,digits_U=len(str(U)),J=round(J,2),S=round(S,2),S_exact=Sexact is not None,I_inf=round(Iinf,2),
        rho3_untwisted=round(2.25*(S+Iinf)/J,4),rho3_twisted=round(2.25*S/J,4),cusp_proximity=round(arch,2)))
    print(rows[-1])
json.dump(rows,open(f'stream2_c{cc}.json','w'),indent=1)
