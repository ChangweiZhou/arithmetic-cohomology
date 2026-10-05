import sympy as s,json
from pathlib import Path
root=str(Path(__file__).resolve().parents[5])+'/'
c=json.load(open(root+'docs/Parshin/sources/k4-pencil/coefficients.json')); y=s.symbols('y')
q=sum(v*y**i for i,v in enumerate(c['q']));D=sum(v*y**i for i,v in enumerate(c['D'])); a=2*y**4-3;b=2*y**5+4*y**4-6*y-3;U=y*b*(y-1);X=-b/a;N=4*a*a/U
h=s.cancel((y*y*(y-1)**2*a*a*b*b)*((12*X*X+2*N*y)*(24*y*y+2*N*X)-N*N*(2*X+2*y+1)**2))
assert s.denom(h)==1
T=43*53*14593*2450779*185142479719;R=8594249235424298607373
cases=[('denominator',a*b*y*(y-1),-2**29*3**40*5,'q'),('criticalDerivative',s.diff(q,y),-2**81*3**73*359*T,'q'),('hessianNumerator',h,2**160*3**96*T,'q'),('transversality',3-2*y**3,2**9*3**12*5*359,'q'),('parameterDerivative',s.diff(D,y),-15*2**900*3**132*359*727**2*T**3*R**2,'D')]
def expr(p):
    terms=s.Poly(p,y).terms()
    return '+'.join(f'({int(v)})'+(f'*y^{i[0]}' if i[0]>1 else '*y' if i[0] else '') for i,v in terms)
out='''module
public import RequestProject.Parshin.K4Pencil.Polynomials
public import Mathlib.Tactic
/-! Integer Bezout certificates. The generator is untrusted; every identity
below is checked by Lean's kernel. No assertion of an exact resultant value
is inferred from these certificates. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
namespace ArithCoh.Parshin.K4Pencil
variable {R : Type*} [CommRing R]
'''
for name,g,C,fname in cases:
    f=q if fname=='q' else D
    u,v,gcd=s.gcdex(f,g,y); assert gcd==1
    u=s.expand(u*C);v=s.expand(v*C)
    assert all(z.q==1 for z in s.Poly(u,y).all_coeffs()+s.Poly(v,y).all_coeffs())
    if name=='denominator':gexpr='a y*b y*y*(y-1)'
    else:
        out+=f'def {name} (y : R) : R := {expr(g)}\n';gexpr=name+' y'
    out+=f'def {name}Left (y : R) : R := {expr(u)}\ndef {name}Right (y : R) : R := {expr(v)}\n'
    out+=f'theorem {name}_certificate (y : R) :\n    {name}Left y*{fname} y+{name}Right y*({gexpr}) = ({C}:R) := by\n  unfold {name}Left {name}Right {fname}'+ (' a b' if name=='denominator' else ' '+name)+'\n  ring\n'
    out+=f'theorem {name}_nonzero {{K : Type*}} [Field K] {{y : K}}\n    (hq : {fname} y = 0) (hC : ({C}:K) ≠ 0) : {gexpr} ≠ 0 := by\n  intro hg\n  have h := {name}_certificate y\n  rw [hq, hg] at h\n  simp only [mul_zero, zero_add] at h\n  exact hC h.symm\n'
out+='end ArithCoh.Parshin.K4Pencil\n'
open(root+'RequestProject/Parshin/K4Pencil/Certificates.lean','w').write(out)
print('generated',len(out),'bytes')
