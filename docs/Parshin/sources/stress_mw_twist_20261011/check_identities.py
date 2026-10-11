import sympy as sp
X,Z,Y,u,v,r,s,A,b,C,D,T=sp.symbols('X Z Y u v r s A b C D T')
f0=X**4-8*X**3*Z-16*X*Z**3-4*Z**4
assert sp.expand((X**2+2*Z**2)*(X**2-8*X*Z-2*Z**2)-f0)==0
F=sp.expand(s*v**2*(X*Z-Y**2)**2-s*u**2*f0-r*u**2*X**2*Z**2)
P4=sp.Poly(F,Y)
Acoef=P4.coeff_monomial(Y**4); Q2=P4.coeff_monomial(Y**2); Q4=P4.coeff_monomial(1)
print("A =",sp.factor(Acoef))
def bdisc(G):  # binary form discriminant in X (dehomogenize Z=1, degree kept)
    g=sp.Poly(sp.expand(G.subs(Z,1)),X); return sp.factor(sp.discriminant(g))
B=r**2-432*s**2; P=(s*v**2-r*u**2)**2-432*s**2*u**4
d1=bdisc(Q4); d2=bdisc(sp.expand(Q2**2-4*Acoef*Q4))
print("Disc(Q4) =",d1, "  matches -64 s^2 u^4 P^2:", sp.simplify(d1-(-64*s**2*u**4*P**2))==0)
print("Disc(Q2^2-4AQ4) =",d2, "  matches -2^18 s^8 u^12 v^12 B^2:", sp.simplify(d2-(-2**18*s**8*u**12*v**12*B**2))==0)
tot=sp.factor(sp.Rational(1,2**8)*Acoef**-3*d1*d2**2)
print("2^-8 A^-3 Disc(Q4) Disc(..)^2 =",tot)
# Ottaviani-Sernesi bookkeeping 28H+12D1+D0 vs exponents
for name,(H,D0,D1,e) in {"u":(1,0,0,28),"s":(sp.Rational(1,2),1,0,15),"B":(0,0,sp.Rational(1,3),4),"P":(0,0,sp.Rational(1,6),2)}.items():
    print(f"  support {name}: 28H+12D1+D0 = {28*H+12*D1+D0}  vs exponent {e}")
# sixth power identity
al=sp.expand((A+b*sp.sqrt(3))**6); r0=A**6+45*A**4*b**2+135*A**2*b**4+27*b**6
s0=A*b*(A**2+b**2)*(A**2+9*b**2)/2
print("alpha^6 = r0+12 s0 sqrt3:", sp.simplify(al-(r0+12*s0*sp.sqrt(3)))==0,
      "  r0^2-432 s0^2=(A^2-3b^2)^6:", sp.expand(r0**2-432*s0**2-(A**2-3*b**2)**6)==0)
# anti-invariant part of (C+D sqrt3)^6
cd=sp.expand((C+D*sp.sqrt(3))**6); anti=sp.factor(sp.expand((cd-cd.subs(sp.sqrt(3),-sp.sqrt(3)))/(2*sp.sqrt(3))))
print("sqrt3-part of (C+D sqrt3)^6 =",anti)
# sharp polynomial
phi=5*T-110592*T**5
print("432 phi^4-1 factor:",sp.factor_list(sp.expand(432*phi**4-1)))
# j-invariant of quotient: binary quartic f0 + c X^2Z^2, I,J
c=sp.symbols('c'); a0,b0,c0,d0,e0=1,-8,c,-16,-4
I=12*a0*e0-3*b0*d0+c0**2; J=72*a0*c0*e0+9*b0*c0*d0-27*a0*d0**2-27*b0**2*e0-2*c0**3
jj=sp.factor(sp.simplify(6912*I**3/(4*I**3-J**2)))
print("I =",sp.expand(I)," J =",sp.factor(J)," j =",jj)
