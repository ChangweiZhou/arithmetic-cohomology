import sympy as sp
X,Y,Z,s,x,y=sp.symbols('X Y Z s x y')
al,be,ga,ep,ze=sp.symbols('alpha beta gamma epsilon zeta')
c1,c2,c3,d1,d2,d3=sp.symbols('c1 c2 c3 d1 d2 d3')
q=al*X**2+be*Y**2+ga*Z**2+ep*X*Z+ze*Y*Z          # no XY term (forced)
Q2=sp.Poly(sp.expand(q**2),X,Y,Z)
# g1(Y,Z): Y^4,Y^3Z coefficients copied from q^2 so that B=q^2-g1-g2 is singular at p1,p2
g1=Q2.coeff_monomial(Y**4)*Y**4+Q2.coeff_monomial(Y**3*Z)*Y**3*Z+c1*Y**2*Z**2+c2*Y*Z**3+c3*Z**4
g2=Q2.coeff_monomial(X**4)*X**4+Q2.coeff_monomial(X**3*Z)*X**3*Z+d1*X**2*Z**2+d2*X*Z**3+d3*Z**4
F=sp.expand(s*q**2+(1-s)*(g1-s*g2))
B=sp.expand(q**2-g1-g2)
# check B has order >=2 at p1=(1:0:0) and p2=(0:1:0)
PB=sp.Poly(B,X,Y,Z)
bad=[m for m in PB.monoms() if m[0]>2 or m[1]>2]
print("monomials of B violating double points at p1,p2:",bad)
print("F(s=0)=g1 (lines through p1):",sp.simplify(F.subs(s,0)-g1)==0, "  F(s)/s^2 at s=oo -> -(-g2)?:",sp.simplify(sp.limit(F/s**2,s,sp.oo)-g2)==0, "  F(1)=q^2:",sp.simplify(F.subs(s,1)-q**2)==0)
import pickle; pickle.dump((F,q,g1,g2),open('fam2.pkl','wb'))
