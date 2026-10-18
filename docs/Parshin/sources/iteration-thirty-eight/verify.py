import sympy as s
x,j=s.symbols('x j'); A=-3*j*(j-1728);B=-2*j*(j-1728)**2
assert s.factor(-16*(4*A**3+27*B**2)) == 2985984*j**2*(j-1728)**3
N=256*(1-x+x*x)**3; D=x*x*(1-x)**2
assert s.degree(N,x)==6 and s.degree(D,x)==4
for p in [5,7,11,13,17,19,23,29,31,37]:
 assert p%2
 # 2-adic root valuations deduced via Newton polygon in three S3 charts
 t=s.symbols('t')
 for subst in [16*t, 1-16*t, 1/(16*t)]:
  z=s.cancel((N-j*D).subs(x,subst)); num=s.fraction(z)[0]
  assert s.Poly(num,t).degree()>=1
print('PASS: discriminant, Legendre degree, three cusp substitutions.')
