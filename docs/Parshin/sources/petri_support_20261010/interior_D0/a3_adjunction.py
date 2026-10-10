"""(a3) C = V(XZ - Y^2 - aU, U^2 - f) in P(1,1,1,2) avoids the 1/2(1,1,1) point [0:0:0:1].
Restrict the ideal to X=Y=Z=0: generic f (15 symbolic coefficients), symbolic a, over Z."""
import sympy as sp
X, Y, Z, U, a = sp.symbols('X Y Z U a')
cs = sp.symbols('c0:15')
qmon = [X**i * Y**j * Z**(4 - i - j) for i in range(5) for j in range(5 - i)]
f = sum(c * m for c, m in zip(cs, qmon))
g1 = X*Z - Y**2 - a*U
g2 = U**2 - f
r1 = g1.subs({X: 0, Y: 0, Z: 0})
r2 = sp.expand(g2.subs({X: 0, Y: 0, Z: 0}))
print("g1|_{X=Y=Z=0} =", r1, "   g2|_{X=Y=Z=0} =", r2)
print("=> U^2 lies in (X,Y,Z,g1,g2) over Z[a,c]; so V(X,Y,Z) ∩ C = V(U^2) = empty in P(1,1,1,2)")
# adjunction degree
weights = [1, 1, 1, 2]; degs = [2, 4]
print("omega_P = O(-%d); omega_C = O(%d)" % (sum(weights), sum(degs) - sum(weights)))
# deg O(1) on C = (2*4)/(1*1*1*2) = 4 = 2g-2 with g = 3
print("deg_C O(1) = d1*d2/prod(weights) =", sp.Rational(2*4, 1*1*1*2), "= 2g-2 for g =", (sp.Rational(8, 2) + 2) / 2)
