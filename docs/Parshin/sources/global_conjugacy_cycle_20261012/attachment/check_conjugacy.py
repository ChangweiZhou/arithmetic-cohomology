from pathlib import Path
import sympy as s,json
from sympy.polys.domains import QQ_I
q=s.symbols('q'); I=s.I
K=QQ_I.frac_field('q'); Q=K.gens[0]; ii=K.convert(I)
T=lambda X:((-1-ii)*X+2)/(X+1-ii)
z=lambda X:-16*(X-2)**2*(X+1)**2/((X*X+2)*(X*X+8*X-2))
N=lambda X:4*(X-2)*(X+1)*(X*X+2*X+10)*(5*X*X-2*X+2)
D=lambda X:(X*X+2)*(X*X+8*X-2)*(X**4-4*X**3+8*X*X+8*X+4)*(17*X**4+20*X**3-24*X*X-40*X+68)
R=lambda X:(X-2)*(X*X-10*X-2)*(7*X*X+8*X-8)*(X**3+8*X*X+10*X+12)*(X**4+2*X*X-4*X+2)*(13*X**4-8*X**3+24*X*X+16*X+52)
checks=[]
def check(name,expr):
 assert not expr, (name,K.to_sympy(expr));checks.append(name)
check('source parameter invariant',N(T(Q))**2/D(T(Q))-N(Q)**2/D(Q))
check('order three',T(T(T(Q)))-Q)
check('z transform',z(T(Q))-4*(ii*z(Q)+12)/(z(Q)+4*ii))
rows=json.loads((Path(__file__).with_name('inputs') / 'gluing_variants.json').read_text())
rep=K.from_sympy(s.sympify(list(rows.values())[1]['representative']))
C=K.convert(s.Rational(2568,65))+ii*K.convert(s.Rational(13352,195))
W=C/(Q+1-ii)**8
check('exact conjugacy square witness',R(T(Q))-rep*W**2)
primes=[]
# old odd sigma primes q18,z65; the alternative root is inverse T applied to old.
for i in (34,55):
 fun=lambda x:(((-1-i)*x+2)*pow((x+1-i)%89,-1,89))%89
 inv=fun(fun(18)); zz=int(s.rem(s.Poly(-16*(q-2)**2*(q+1)**2,q),s.Poly(q-inv,q)).nth(0))
 znew=(-16*(inv-2)**2*(inv+1)**2*pow(((inv*inv+2)*(inv*inv+8*inv-2))%89,-1,89))%89
 assert fun(inv)==18
 primes.append({'i':i,'old_q':18,'old_z':65,'alternative_q':inv,'alternative_z':znew})
print(json.dumps({'checks':checks,'T':str(K.to_sympy(T(Q))),'witness':str(K.to_sympy(W)),'reappearance_at_89':primes},indent=2))
Path(__file__).with_name('conjugacy_results.json').write_text(json.dumps({'checks':checks,'T':str(K.to_sympy(T(Q))),'witness':str(K.to_sympy(W)),'reappearance_at_89':primes},indent=2))
