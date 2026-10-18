#!/usr/bin/env python3
"""Exact degree-2 audit of Claude pinned9d346bb2; no shared-repo edits."""
import json
import sympy as S
X,Y,Z,t=S.symbols('X Y Z t')
a,b,c,e,z=S.symbols('alpha beta gamma epsilon zeta')
c1,c2,c3,d1,d2,d3=S.symbols('c1 c2 c3 d1 d2 d3')
q=a*X**2+b*Y**2+c*Z**2+e*X*Z+z*Y*Z
g1=b**2*Y**4+2*b*z*Y**3*Z+c1*Y**2*Z**2+c2*Y*Z**3+c3*Z**4
g2=a**2*X**4+2*a*e*X**3*Z+d1*X**2*Z**2+d2*X*Z**3+d3*Z**4
F=S.expand(t*q**2+(1-t)*(g1-t*g2))
Q=t*a*X**2+b*Y**2+t*e*X*Z+z*Y*Z+t*c*Z**2
R=t*(e**2+2*a*c-d1)*X**2+(c1-z**2)*Y**2+t*(2*c*e-d2)*X*Z+c2*Y*Z+(t*c**2+c3-t*d3)*Z**2
assert S.expand(F-Q**2-(1-t)*Z**2*R)==0
Q0=t*a*X**2+b*Y**2
assert S.expand(F.subs(Z,0)-Q0**2)==0
assert S.expand(S.diff(F,Z).subs(Z,0)-2*Q0*(t*e*X+z*Y))==0
for v in (X,Y,Z):
    assert S.rem(S.Poly(S.diff(F,v).subs(Z,0),Y),S.Poly(Q0,Y))==0
K=b*(e**2+2*a*c-d1)-a*(c1-z**2)
assert S.expand(b*R.subs(Z,0)-t*K*X**2-(c1-z**2)*Q0)==0

# Finite-chart normal form: q(P)=gamma drops out after constant/linear removal.
x,y=S.symbols('x y')
purex,purey=S.symbols('purex purey')
local=S.expand(F.subs({X:x,Y:y,Z:1})/t)
terms={mon:coef for mon,coef in S.Poly(local,x,y).terms() if sum(mon)>=2}
local2=sum(coef*x**mon[0]*y**mon[1] for mon,coef in terms.items())
assert S.expand(local2.coeff(x,1).coeff(y,1)-2*e*z)==0
# Quartic/cubic terms are 2LQ+Q^2 after A=sqrt(t)*alpha etc.
quartic=S.expand(t*a**2*x**4+2*a*b*x**2*y**2+b**2*y**4/t)
cubic=S.expand(2*t*a*e*x**3+2*a*z*x**2*y+2*b*e*x*y**2+2*b*z*y**3/t)
assert S.expand(quartic-(t*a*x**2+b*y**2)**2/t)==0
assert S.expand(cubic-2*(t*e*x+z*y)*(t*a*x**2+b*y**2)/t)==0

# An exact rational A4+A2 counterexample at infinity.
vals={a:S.Rational(1,2),b:-1,c:S.Rational(1,2),e:0,z:0,
 c1:0,c2:1,c3:S.Rational(-1,2),d1:S.Rational(1,2),d2:S.Rational(1,2),d3:0,t:2}
star=S.expand(F.subs(vals))
expected=(X**2-Y**2+Z**2)**2+Z**3*(X-Y)
assert S.expand(star-expected)==0
assert S.discriminant(g1.subs(vals).subs({Y:x,Z:1}),x)==-59
assert S.discriminant(g2.subs(vals).subs({X:x,Z:1}),x)==-S.Rational(35,256)

# Formal splitting criterion: solve derivative in y to order z^6 over Q.
def splitting_coeffs(sign):
    f=S.expand(star.subs({X:1,Y:sign+y,Z:x}))
    yy=0
    for n in range(1,7):
        kn=S.Symbol('k'+str(n))
        expr=S.series(S.diff(f,y).subs(y,yy+kn*x**n),x,0,n+1).removeO().coeff(x,n)
        root=S.solve(expr,kn)
        assert len(root)==1
        yy+=root[0]*x**n
    psi=S.series(f.subs(y,yy),x,0,7).removeO().expand()
    return str(yy), {str(n):str(psi.coeff(x,n)) for n in range(2,7)}
plus_series,plus_coeffs=splitting_coeffs(1)
minus_series,minus_coeffs=splitting_coeffs(-1)
assert plus_coeffs['2']=='0' and plus_coeffs['3']=='0' and plus_coeffs['4']=='0' and plus_coeffs['5']=='-1/2'
assert minus_coeffs['2']=='0' and minus_coeffs['3']=='2'

# Finite rank-one classification checks after square-root coordinate normalization.
u,w,m,E,Zeta,B=S.symbols('u w m E Zeta B')
rank1=S.expand(B*w**2+2*(E*u+Zeta*(w+m*u))*(u**2+(w+m*u)**2)+(u**2+(w+m*u)**2)**2)
psi3=S.expand(rank1.subs(w,0)).coeff(u,3)
assert S.expand(psi3-2*(E+m*Zeta)*(1+m*m))==0
b21=S.expand(rank1).coeff(u,2).coeff(w,1)
psi4=(1+m*m)**2-b21**2/(4*B)
# Isotropic branch m^2=-1 gives 4(E+m Zeta)^2/B.
assert S.rem(S.Poly(S.expand(B*psi4-4*(E+m*Zeta)**2),m),S.Poly(m*m+1,m))==0
# Axis-kernel m=0, E=0: quartic coefficient 1-Zeta^2/B.
assert S.simplify(psi4.subs({m:0,E:0})-(1-Zeta**2/B))==0

out={
 'global_identity':'F=Q_t^2+(1-t)Z^2 R_t, verified symbolically',
 'permanent_projective_singularities':'Q_t(X,Y,0)=0, all three partials vanish',
 'node_condition':'t*(1-t)*alpha*beta*K !=0, K=beta*(epsilon^2+2 alpha gamma-d1)-alpha*(c1-zeta^2)',
 'counterexample':str(star),
 'A4_at_1_1_0':{'critical_y':plus_series,'psi_coefficients':plus_coeffs},
 'A2_at_1_minus1_0':{'critical_y':minus_series,'psi_coefficients':minus_coeffs},
 'g1_discriminant':'-59','g2_discriminant':'-35/256',
 'checks':'all assertions passed; exact rational and symbolic arithmetic'
}
print(json.dumps(out,indent=2))
