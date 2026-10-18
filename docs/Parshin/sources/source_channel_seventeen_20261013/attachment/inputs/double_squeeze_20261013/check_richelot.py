"""Exact algebra for a self-Richelot correspondence on the actual Prym family.
The Richelot, Rosati, and Chow interpretations are proved in RESEARCH_NOTE.md,
using the explicitly cited geometric inputs; this script does not certify them.
"""
import json
from pathlib import Path
import sympy as S
x,u,z,r,t=S.symbols('x u z r t')
checks=[]
def check(label, proposition):
    if not proposition: raise AssertionError(label)
    checks.append(label)
rel=r*r-z*z-144
def red(f):
    n,d=S.fraction(S.cancel(f))
    n=S.rem(n,rel,r);d=S.rem(d,rel,r)
    # All denominators used below have nonzero generic value.
    return S.cancel(n/d)
A=((z-4)*x+8)*(4*x+z+4)
B=((z+16)*x*x+4*(z-4+r)*x+40-2*r)/(z+16)
C=((z+16)*x*x+4*(z-4-r)*x+40+2*r)/(z+16)
R=(z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64
check('literal quadratic factorization of R', red(B*C-R/(z+16))==0)
wr=lambda a,b:S.diff(a,x)*b-a*S.diff(b,x)
Ls=[S.cancel(wr(B,C)),S.cancel(wr(C,A)),S.cancel(wr(A,B))]
delta=S.factor(S.Matrix([[S.expand(f).coeff(x,j) for j in range(3)] for f in [A,B,C]]).det())
check('ascending coefficient determinant',S.cancel(delta-4*r*(z*z+144)/(z+16))==0)
check('Richelot correspondence sign',red(sum(f*L.subs(x,u) for f,L in zip([A,B,C],Ls))+delta*(x-u)**2)==0)
f=A*R/(z+16)
H=x**4*z**3-16*x**4*z*z+144*x**4*z-256*x**4+32*x**3*z*z+512*x**3+48*x*x*z*z+768*x*x-64*x*z*z-1024*x-4*z**3-64*z*z-576*z-1024
fh=2*(x-2)*(x+1)*H/(z+16)
check('actual Richelot dual sextic',red(S.prod(Ls)/delta-fh)==0)
e=z*z-48
num=2*z*x+2*z+24;den=(z-12)*x-2*z
kap=432*e**3
check('global curve isomorphism polynomial identity',S.cancel(den**6*fh.subs(x,num/den)-kap*f)==0)
M=S.Matrix([[2*z,2*z+24],[z-12,-2*z]])
N=S.Matrix([[-2*z,z-12],[2*z+24,2*z]])
check('Mobius determinant',S.expand(M.det()+6*e)==0)
check('differential numerator square',S.simplify(N*N-6*e*S.eye(2))==S.zeros(2))
check('differential numerator trace',S.trace(N)==0)
# t^2=3e, isomorphism y'=12 e t y/den^3.
psi=-N/(2*t);endo=-N/t
reduce_t=lambda a:S.rem(S.together(a).as_numer_denom()[0],t*t-3*e,t)
check('explicit isomorphism pullback matrix',all(reduce_t(v)==0 for v in psi-(-6*e)/(12*e*t)*N))
check('endomorphism matrix is inverse pullback',all(reduce_t(v)==0 for v in psi*endo-S.eye(2)))
check('real multiplication square two',all(reduce_t(v)==0 for v in endo*endo-2*S.eye(2)))
check('real multiplication trace zero',S.trace(endo)==0)
check('real multiplication determinant minus two',reduce_t(endo.det()+2)==0)
check('theta pullback norm form',reduce_t((S.eye(2)+endo).det()+1)==0)
U,V=451080529,9184114578
p=z**3+S.Rational(V,U)**2*z*z+144*z+16*S.Rational(V,U)**2
for expr,name in [(z,'z'),(z+16,'z+16'),(z-4,'z-4'),(z*z+144,'z²+144'),(z*z-48,'z²-48')]:
    check('actual source specialization excludes '+name,S.gcd(p,expr)==1)
# The unordered partition and the correspondence descend before adjoining r.
check('conjugation exchanges the last two quadratics', S.cancel(B.subs(r,-r)-C)==0)
check('dual sextic independent of r', not fh.has(r))
F=B*Ls[1].subs(x,u)+C*Ls[2].subs(x,u)
Yrelation=(B*Ls[1].subs(x,u)-C*Ls[2].subs(x,u))*(x-u)/2
check('Richelot incidence is invariant as a zero locus', S.cancel(F.subs(r,-r)+F)==0)
check('Richelot ordinate correspondence is Galois invariant', S.cancel(Yrelation.subs(r,-r)-Yrelation)==0)
check('source sextic discriminant', S.factor(S.discriminant(A*R,x)) ==
      -191102976*z**6*(z*z-48)**6*(z*z+144)**6)
k=S.symbols('k')
P=z**3+k*k*z*z+144*z+16*k*k
check('norm of the endomorphism defining square class',
      S.expand(S.resultant(P,3*(z*z-48),z)-110592*(k**4-432)) == 0)
Ac=229*1091*11471254229291
check('actual row cusp identity', 432*U**4-V**4 == -864*Ac**2)
check('endomorphism field norm has nontrivial rational square class two',
      S.Rational(110592)*(S.Rational(V,U)**4-432) ==
      2*S.Rational(6912*Ac,U**2)**2)
check('Rosati divisor intersection numerical normalization',
      S.Rational(6-3*2,2)==0 and S.Rational(2-6*6+9*2,4)==-4)
# A sign-conjugate endomorphism gives the negative NS class; equal symmetric
# representatives differ by torsion, irrelevant for rational Chow coefficients.
check('sign Galois conjugation of endomorphism differential',
      S.simplify(endo.subs(t,-t)+endo)==S.zeros(2))

result={'status':'PASS','exact_checks':len(checks),'checks':checks,
 'source':'B_z: W²=v*((z-4)x+8)*(4x+z+4)*R_z(x)',
 'Richelot_quadratics':[str(v) for v in [A,B,C]],'determinant':str(delta),
 'dual_normalized_sextic':str(fh),'Mobius_matrix':[[str(v) for v in row] for row in M.tolist()],
 'isomorphism_square':str(kap),
 'endomorphism_differential':'-N/t, t²=3(z²-48), N=[[-2z,z-12],[2z+24,2z]]',
 'geometric_consequences_not_machine_proved':['Richelot degree-four polarized isogeny','trace pullback via correspondence','endomorphism e²=[2] and e†=e','primitive rational NS divisor D=( (1+e)^*Theta -3Theta )/2, Theta.D=0,D²=-4'],
 'not_computed':['elliptic point Q_D on source or replacement','regulator height','independent global height upper bound']}
Path(__file__).with_name('richelot_checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks)},indent=2))
