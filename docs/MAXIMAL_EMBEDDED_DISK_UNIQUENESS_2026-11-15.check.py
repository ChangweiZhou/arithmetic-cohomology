# Check: on the square torus C/Z[i] and the hexagonal torus C/Z[rho], the quadratic differential
# phi = -wp(z) dz^2 equals -(dw/w)^2 on the Voronoi cell, where w is the Riemann map of the cell
# (w(0)=0).  Equivalently  wp(z) * (z'(w))^2 * w^2 = 1  with z(w) the Schwarz-Christoffel map.
from mpmath import mp, mpf, mpc, quad, gamma, pi, sqrt, exp, nsum, inf, findroot
mp.dps = 30

def wp(z, w1, w2, M=60):
    # Weierstrass p by direct lattice sum (Eisenstein-style symmetric truncation), adequate for a check
    s = 1/z**2
    for m in range(-M, M+1):
        for n in range(-M, M+1):
            if m == 0 and n == 0: continue
            l = m*w1 + n*w2
            s += 1/(z-l)**2 - 1/l**2
    return s

def sc(w, n, C):
    # z(w) = C * int_0^w (1 - t^n)^(-2/n) dt   (regular n-gon), straight path
    f = lambda s: (1 - (s*w)**n)**(-mpf(2)/n) * w
    return C*quad(f, [0, 1])

for name, n, w1, w2, inradius in [("square", 4, mpc(1), mpc(0,1), mpf(1)/2),
                                   ("hexagon", 6, mpc(1), mpc(-0.5, sqrt(3)/2), mpf(1)/2)]:
    # C fixed by: midpoint of a side is at distance inradius. Side midpoints are images of
    # w = exp(i*pi/n) (vertices at n-th roots of unity).
    I = quad(lambda s: (1 + s**n)**(-mpf(2)/n), [0, 1])      # |z(e^{i pi/n})|/C
    C = inradius / I
    print(name, "conformal radius at centre R =", C, " area bound sqrt(A/pi) =",
          sqrt((1 if n==4 else sqrt(3)/2)/pi))
    for w in [mpc(0.3, 0.1), mpc(-0.2, 0.55), mpc(0.6, -0.5), mpc(0.05, 0.9)]:
        z = sc(w, n, C)
        # rotate so that vertices/sides match the lattice Voronoi cell:
        # square: vertices of SC image lie on the real/imag axes at distance C*K; the Voronoi square
        # has side midpoints on the axes, so rotate by pi/4.  hexagon: Voronoi cell of Z[rho] has side
        # midpoints at angle 0 (towards lattice point 1), SC vertices at angle 0 -> rotate by pi/6.
        rot = exp(1j*pi/n)
        zz = z*rot
        dz = C*(1 - w**n)**(-mpf(2)/n)*rot
        val = wp(zz, w1, w2) * dz**2 * w**2
        print("   w =", w, " wp(z) z'(w)^2 w^2 =", mp.nstr(val, 8))
