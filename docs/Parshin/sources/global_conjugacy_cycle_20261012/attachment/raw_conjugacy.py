from pathlib import Path
import sympy as s,json
from sympy.polys.domains import QQ_I
from gluing_formula import reconstruction_scalar
q=s.symbols('q'); I=s.I; K=QQ_I.frac_field('q'); Q=K.gens[0];ii=K.convert(I)
T=((-1-ii)*Q+2)/(Q+1-ii)
data=list(json.loads((Path(__file__).with_name('inputs') / 'gluing_variants.json').read_text()).values())[0]
params=[s.sympify(data[n]) for n in ('beta','a','b')]
def eval_expr(expr,at):
 n,d=s.fraction(s.cancel(expr,extension=I))
 def ev(poly):
  ans=K.zero
  for a in s.Poly(poly,q,extension=I).all_coeffs():ans=ans*at+K.from_sympy(a)
  return ans
 return ev(n)/ev(d)
b,a,c=[eval_expr(e,Q) for e in params];bt,at,ct=[eval_expr(e,T) for e in params]
oldT=27*ii*reconstruction_scalar(K(-1),bt,at,ct)
new=27*ii*reconstruction_scalar(K(2),b,a,c)
ratio=oldT/new
n,d=s.fraction(K.to_sympy(ratio));fn=s.factor_list(n,q,extension=I);fd=s.factor_list(d,q,extension=I)
assert all(e%2==0 for f,e in fn[1]+fd[1])
c0=s.expand(fn[0]/fd[0]);re,im=c0.as_real_imag();norm=s.sqrt(re*re+im*im);u=s.sqrt((norm+re)/2);v=im/(2*u)
assert u.is_Rational and v.is_Rational
W=s.cancel((u+I*v)*s.sympify(s.prod(f**(e//2) for f,e in fn[1]))/s.sympify(s.prod(f**(e//2) for f,e in fd[1])),extension=I)
assert not (K.from_sympy(W)**2-ratio)
print('Raw scalar conjugacy verified. witness numerator / denominator degrees:',s.degree(s.fraction(W)[0],q),s.degree(s.fraction(W)[1],q),flush=True)
# Evaluate actual scalar with exact gaussian reduction modulo p².
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
P=s.Poly(451080529**2*N*N-9184114578**2*D,q).primitive()[1];p=89;m=p*p
new_e=K.to_sympy(new);ne,de=s.fraction(new_e)
def evmod(poly,r,ir):
 ans=0
 for c in s.Poly(poly,q,extension=I).all_coeffs():
  ar,ai=s.expand(c).as_real_imag(); cv=(int(s.numer(ar))*pow(int(s.denom(ar)),-1,m)+ir*int(s.numer(ai))*pow(int(s.denom(ai)),-1,m))%m
  ans=(ans*r+cv)%m
 return ans
rows=[]
for q0,i0 in [(23,34),(30,55)]:
 qr=(q0-int(P.eval(q0))*pow(int(P.diff().eval(q0)),-1,m))%m
 ir=(i0-(i0*i0+1)*pow(2*i0,-1,m))%m
 sig=evmod(ne,qr,ir)*pow(evmod(de,qr,ir),-1,m)%m
 assert sig%p==0 and sig!=0
 rows.append({'p':p,'q_modp':q0,'i_modp':i0,'q_modp2':qr,'i_modp2':ir,'sigma2_modp2':sig,'valuation':1})
print(rows)
Path(__file__).with_name('raw_conjugacy_results.json').write_text(json.dumps({'relation':'sigma0(T(q))=sigma2(q)*W(q)^2','W':str(W),'W_factorization_num':str(fn),'W_factorization_den':str(fd),'constant_sqrt':str(u+I*v),'new_ramification_at_89':rows},indent=2))
