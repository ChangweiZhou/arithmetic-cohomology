"""(d)/(f) Resultants among the special divisors {a=0, 4a^4=1, a=inf} on [u:v],
the Bezout certificate, the Morse normal form at a node (for (b)), the char-2
reduction of both models, and the degree / slope bookkeeping on B.
"""
from sympy import symbols, resultant, discriminant, factor, expand, simplify, Poly, factorint, Rational, sqrt

a, u, v, y, zz, vv, z0 = symbols('a u v y z vv z0')

# Bezout certificate in Z[a]
print("4a^3*a - (4a^4-1) =", expand(4*a**3*a - (4*a**4 - 1)))
print("Res_a(a, 4a^4-1) =", resultant(a, 4*a**4 - 1, a))
# homogeneous: forms in (u,v); resultant of binary forms = resultant of dehomogenised with care
# Res(u, 4u^4 - v^4): set v=1 (u has degree 1, no root at infinity) -> Res_u(u, 4u^4-1)
print("Res(u, 4u^4 - v^4) [binary forms] =", resultant(u, 4*u**4 - 1, u))
# Res(v, 4u^4 - v^4): dehomogenise u=1 -> Res_v(v, 4 - v^4)
print("Res(v, 4u^4 - v^4) [binary forms] =", resultant(v, 4 - v**4, v))
print("Res(u, v) = 1")
print("disc(4a^4 - 1) =", discriminant(4*a**4 - 1, a), "=", factorint(abs(discriminant(4*a**4 - 1, a))))
print("Res(2a^2-1, 2a^2+1) =", resultant(2*a**2 - 1, 2*a**2 + 1, a))
print("homogeneous Bezout: v^4 = 4u^3*u - (4u^4 - v^4):", expand(4*u**3*u - (4*u**4 - v**4)) == v**4)

# Morse normal form at the node (chart X=1), with 2a^2 z0^2 = 1:
f = (zz - y**2)**2 - a**2*(1 + zz**4)
loc = expand(f.subs(zz, z0 + vv))
c0 = expand(f.subs({y: 0, zz: z0}))
morse = -2*vv**2*(1 + 2*a**2*z0*vv + a**2*vv**2/2) - 2*y**2*(z0 + vv - y**2/2)
diff_ = expand(loc - c0 - morse)
# reduce modulo 2a^2 z0^2 - 1 (treat a^2 = 1/(2 z0^2))
diff_red = simplify(diff_.subs(a**2, 1/(2*z0**2)))
print("\nMorse identity f(1,y,z0+v) - f(1,0,z0) == -2v^2(1+2a^2 z0 v + a^2 v^2/2) - 2y^2(z0 + v - y^2/2) "
      "mod (2a^2z0^2-1):", diff_red == 0)
print("critical value c0 = f(1,0,z0) mod (2a^2 z0^2 - 1):", simplify(c0.subs(a**2, 1/(2*z0**2))),
      "; times 4a^2:", factor(simplify((4*a**2*c0).subs(z0**2, 1/(2*a**2)).subs(z0**4, 1/(4*a**4)))))
print("=> local ring W[[s,t]]/(st - c0/2), c0/2 = (1-4a^4)/(8a^2); thickness k = v_p(4a^4-1) for p odd, p not| a")

# char 2
X, Y, Z, U = symbols('X Y Z U')
F = (X*Z - Y**2)**2 - a**2*(X**4 + Z**4)
sq = (X*Z + Y**2 + a*X**2 + a*Z**2)**2
print("\nchar 2: F - (XZ + Y^2 + aX^2 + aZ^2)^2 has all coefficients even:",
      all(c % 2 == 0 for c in Poly(expand(F - sq), X, Y, Z, a).coeffs()))
print("char 2: U^2 - X^4 - Z^4 - (U + X^2 + Z^2)^2 coefficients even:",
      all(c % 2 == 0 for c in Poly(expand(U**2 - X**4 - Z**4 - (U + X**2 + Z**2)**2), X, Z, U).coeffs()))

# Degrees on B
lamB = Rational(1); HB = 1; D0B = 8; D1B = 0
print("\nOn B: 9 lambda.B =", 9*lamB, " = H.B + Delta0.B + 3 Delta1.B =", HB + D0B + 3*D1B)
print("H.B / (2 Delta0.B) =", Rational(HB, 2*D0B), "; 3 lambda.B / delta.B =", 3*lamB/(D0B + D1B))
print("12 lambda = kappa + delta -> kappa.B =", 12*lamB - D0B)
# pull-back check on B' (a = t^2): H.B' = 2, delta.B' = 16, lambda.B' = 2
print("double cover B' (a = t^2): H.B'=2 (det = a = t^2), delta.B' = 2 nodes x 8 roots of 4t^8-1 = 16, "
      "9 lambda.B' = 18 -> lambda.B' = 2 = 2 lambda.B; disc(4t^8-1) nonzero:",
      discriminant(4*a**8 - 1, a) != 0)
