import sympy as s
from sympy.polys.domains import QQ_I
from pathlib import Path
import json
K=QQ_I.frac_field('q'); q=K.gens[0]; i=K.convert(s.I)
rats=lambda n,d=1: K.convert(n)/K.convert(d)
z=-16*(q-2)**2*(q+1)**2/((q*q+2)*(q*q+8*q-2))
ar=8*(z-4)/(z+16);br=-48/(z+16);cr=16*(z+4)/(z+16);dr=(64-4*z)/(z+16)
w0=80/(z+16)
opp=-(cr+2*q*(br-w0)+ar*q*q)/(ar*q+2*q*q+w0)-q
S=lambda x:x*x+(ar+q+opp)*x+dr/(q*opp)
delta=i*3456*z*(z*z+144)/((z+16)**3*(q-opp)*S(q)*S(opp))
qp=(-ar-q-opp+delta)/2;qm=(-ar-q-opp-delta)/2
r1=-8/(z-4);r2=-(z+4)/4
D=(qp-r2)/(qp-opp)
m=lambda x:D*(x-opp)/(x-r2)
B=m(qm);h1=m(r1);h2=m(q);a=-h1-h2;b=h1*h2
print('Mobius parameters ready',flush=True)
def mu(A,B,a,b):
    return B*(B-1)*(B-A)*(a*a*A*A*B*B-2*a*a*A*B*B+a*a*B*B+2*a*b*A*A*B-2*a*b*A*B*B-2*a*b*A*B+2*a*b*B*B+2*a*A*A*B*B-2*a*A*B**3-2*a*A*B*B+2*a*B**3+b*b*A*A-2*b*b*A*B+b*b*B*B+2*b*A*A*B-4*b*A*B**3+4*b*A*B*B-4*b*A*B+2*b*B**3+A*A*B*B-2*A*B**3+B**4)
q_sym=s.symbols('q'); out={}
for alpha,minus_lambda in [(rats(-1),27*i),(rats(2),27*i),(rats(1,2),216*i)]:
    sig=minus_lambda*mu(alpha,B,a,b)
    num,den=s.fraction(K.to_sympy(sig))
    fn=s.factor_list(num,q_sym,extension=s.I)
    fd=s.factor_list(den,q_sym,extension=s.I)
    print('alpha',alpha,'factors computed',flush=True)
    rep=fn[0]/fd[0]
    for pol,e in fn[1]+fd[1]:
        if e%2:rep*=pol
    rep=s.expand(rep)
    print('REP:',s.factor(rep,extension=s.I),flush=True)
    out[str(alpha)]={'representative':str(rep),'numerator_factors':str(fn),'denominator_factors':str(fd),'beta':str(K.to_sympy(B)),'a':str(K.to_sympy(a)),'b':str(K.to_sympy(b))}
Path(__file__).with_name('gluing_variants.json').write_text(json.dumps(out,indent=2))
