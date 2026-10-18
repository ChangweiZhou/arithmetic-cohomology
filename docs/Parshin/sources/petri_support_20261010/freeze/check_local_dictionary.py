#!/usr/bin/env python3
"""Independent sympy re-check of the matrix/polynomial content of the Lean local Petri dictionary
(origin/codex/parshin-ramification a9a1ae8). Not a Lean check; checks the displayed formulas only."""
import sympy as sp
ok = True
def check(name, cond):
    global ok
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    ok = ok and bool(cond)

s, tau, a = sp.symbols('s tau a')
# IterationTwentyOne/WeightedPetri.lean:84-90 weightedPetriMatrix
Wm = sp.Matrix([[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[0,0,s,0,0,0]])
check("weighted_petri_det: det = -s (WeightedPetri.lean:87)", sp.expand(Wm.det() + s) == 0)
# Smith form of weighted Petri over Z_(p): cokernel R/(s) (PetriCokernel.lean:44-52); check gcd of 5x5 minors = 1
minors5 = [Wm.minor_submatrix(i, j).det() for i in range(6) for j in range(6)]
check("weighted Petri: some 5x5 minor is a unit (so cokernel is cyclic, = R/(s))", any(m in (1, -1) for m in minors5))

# PicardXLH/Cokernel.lean:12-15 petriMul = diag(1,1,1,1,s,s)
check("petriMul det = s^2", sp.diag(1,1,1,1,s,s).det() == s**2)
# PetriContactNormalForm/Cokernel.lean:10-13 contactMul = diag(1,1,1,1,s,s*tau)
check("contactMul det = s^2 tau", sp.expand(sp.diag(1,1,1,1,s,s*tau).det() - s**2*tau) == 0)

# PetriWronskianBoundary/PrincipalParts + BoundaryPacket: det = s^2 det(O) a0^2 Wr(b,c)
a0,a1,b0,b1,c0,c1 = sp.symbols('a0 a1 b0 b1 c0 c1')
u = sp.symbols('u')
A = a0 + a1*u; Bp = b0 + b1*u; Cp = c0 + c1*u
def pp(f):
    f = sp.expand(f); return [f.coeff(u, 0), f.coeff(u, 1)]
PP = sp.Matrix([[pp(A*Bp)[0], pp(A*Cp)[0]], [pp(A*Bp)[1], pp(A*Cp)[1]]])
Wr = b0*c1 - c0*b1
check("wronskian_common_factor: det PP(ab,ac) = a0^2 Wr(b,c) (PrincipalParts.lean:86-89)", sp.expand(PP.det() - a0**2*Wr) == 0)
O = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f'o{i}{j}'))
Bm = sp.Matrix(4, 2, lambda i, j: sp.Symbol(f'B{i}{j}'))
packet = sp.BlockMatrix([[O, s*Bm], [sp.zeros(2, 4), s*PP]]).as_explicit()
check("boundaryPacket_det = s^2 det(O) a0^2 Wr (BoundaryPacket.lean:25-28)",
      sp.expand(packet.det() - s**2*O.det()*a0**2*Wr) == 0)

# LocalWronskian: branch chart (b, (a+u^2) b) -> 2u b^2 ; ordinary (b, u b) -> b^2
bb = sp.Function('b')(u)
fw = lambda f, g: sp.expand(f*sp.diff(g, u) - g*sp.diff(f, u))
check("ordinaryWronskian = b^2", sp.simplify(fw(bb, u*bb) - bb**2) == 0)
check("branchWronskian = 2u b^2", sp.simplify(fw(bb, (a + u**2)*bb) - 2*u*bb**2) == 0)

# DoubleConicCompensation/LocalAlgebra.lean
y, z, v = sp.symbols('y z v')
f = (z - y**2)**2 - a**2*(1 + z**4)
check("dy = -4y(z-y^2)", sp.expand(sp.diff(f, y) - (-4*y*(z - y**2))) == 0)
check("dz = 2(z-y^2) - 4a^2 z^3", sp.expand(sp.diff(f, z) - (2*(z - y**2) - 4*a**2*z**3)) == 0)
fz = f.subs(y, 0)
check("center_parameter: 4a^2 f(0,z) - (1-4a^4) in ideal(2a^2z^2-1)",
      sp.rem(sp.expand(4*a**2*fz - (1 - 4*a**4)), 2*a**2*z**2 - 1, z) == 0)
check("4a^4 - 1 = (2a^2-1)(2a^2+1)", sp.expand((2*a**2 - 1)*(2*a**2 + 1) - (4*a**4 - 1)) == 0)
# Arithmetic.lean: movingInteger m = 4*5^(4m)-1, finiteLedger = 2 log M, finite_compensation
import math
for m in range(1, 8):
    M = 4*5**(4*m) - 1
    assert M % 2 == 1 and M % 5 == 4
    led = 2*math.log(M)
    assert 8*m*math.log(5) < led
    assert m*math.log(5) - 2*led < -15*m*math.log(5)
    fac = sp.factorint(M)
    assert abs(sum(2*e*math.log(q) for q, e in fac.items()) - led) < 1e-9
    if m <= 3:
        print(f"   m={m}: M={M}={fac}; m log5 - 2*finiteLedger = {m*math.log(5)-2*led:.4f}, -15 m log5 = {-15*m*math.log(5):.4f}")
check("movingInteger: odd, = 4 mod 5, finiteLedger_exact/lower, finite_compensation for m=1..7", True)

# Weighted canonical model q = aU (WeightedPetri presentation xz - y^2 - s W): cokernel R/(a)
# Fifth record 3.1; double-conic chart: y^2 = z - a u, u^2 = 1 + z^4  =>  u^2 - 1 - (y^2 + a u)^4 = 0
U = sp.symbols('U')
check("chart_elimination: substitute z = y^2 + aU into U^2 - 1 - z^4", sp.expand((U**2 - 1 - z**4).subs(z, y**2 + a*U) - (U**2 - 1 - (y**2 + a*U)**4)) == 0)

print("ALL PASS" if ok else "SOME CHECK FAILED")
