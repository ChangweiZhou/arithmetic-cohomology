import json
from pathlib import Path
import sympy as s
q=s.symbols('q');i=s.I
p=q*q-10*q-2;h=13*q**4-8*q**3+24*q*q+16*q+52
A=(q-2)*(7*q*q+8*q-8)*(q**3+8*q*q+10*q+12)*(q**4+2*q*q-4*q+2)
B=(5*q-1-3*i)*(q*q-(2+6*i)*q+6*i)*(17*q*q+(6+10*i)*q-8-2*i)*(73*q*q+(158+114*i)*q-176-66*i)*(q**3-(5+5*i)*q*q-(16+10*i)*q-10-14*i)
C=s.conjugate(B).subs(s.conjugate(q),q)
res={}
data=json.loads(Path(__file__).with_name('gluing_variants.json').read_text())
for j,((name,row),pol) in enumerate(zip(data.items(),[p*h*A,p*h*B,p*h*C])):
    rep=s.sympify(row['representative'])
    cc=s.cancel(rep/pol,extension=i)
    re,im=s.expand(cc).as_real_imag()
    print(name,'CONSTANT=',cc,flush=True)
    # finite constant square test for cc / choices
    sq=None
    for multiplier in (s.Integer(1),s.Integer(-1),i,-i,s.Integer(2),s.Integer(-2),2*i,-2*i):
        aa,bb=s.expand(cc/multiplier).as_real_imag();nn=s.sqrt(aa*aa+bb*bb)
        rr=s.sqrt((nn+aa)/2); ss=bb/(2*rr) if rr!=0 else s.sqrt(-aa)*i
        if rr.is_Rational and ss.is_Rational and s.expand((rr+i*ss)**2-cc/multiplier)==0:
            sq=(str(multiplier),str(rr+i*ss));break
    print('constant square split',sq,flush=True)
    res[name]={'primitive_polynomial':str(s.expand(pol)),'constant':str(cc),'constant_square_split':sq}
for tag,X,Y in [('AB',A,B),('AC',A,C),('BC',B,C)]:
    gcd=s.Poly(X,q,extension=i).gcd(s.Poly(Y,q,extension=i)).as_expr()
    v=s.expand(s.resultant(s.Poly(X,q,extension=i),s.Poly(Y,q,extension=i),q))
    norm=s.expand(v*s.conjugate(v))
    fact=s.factorint(s.Integer(norm))
    print(tag,'gcd',gcd,'resultant norm factors',fact,flush=True)
    res[tag]={'gcd':str(gcd),'resultant':str(v),'norm_factors':{str(k):int(v) for k,v in fact.items()}}
Path(__file__).with_name('compare_variants.json').write_text(json.dumps(res,indent=2))
