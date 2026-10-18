# Double squeeze: a missing stable fibre and a real-multiplication regulator channel

## Scope and provenance

Pinned repository: `ChangweiZhou/arithmetic-cohomology`,
`codex/parshin-branch@420294749182a3e660e594acd611bf800a58da09`.
The push records 85 named Lean theorems, 311 audited declarations and 60 exact
checks for the previous global-conjugacy/canonical-cycle algebra. We read the
receipt; we did not run Lean. This note advances the arithmetic stress candidate
and the independent mechanism on the SAME source/Prym data.

New results here are paper-level arguments with exact algebraic checks. They
are not a new complete BMY score, a new Lean verification, or a proved upper
bound for a Ceresa regulator. The primitive divisor constructed below is an
actual geometric consequence of an explicit correspondence, not an assumed
input called an independent height.

Notation: B_z denotes the genus-two curve; A_z=Jac(B_z) denotes its surface.
Theta is its principal theta divisor. The letter kappa below is a square root
used to define an endomorphism, not the source's canonical Abel--Jacobi map.

## 1. The same arithmetic source and Prym curve

Keep

    u=451080529, v=9184114578=6*17*90040339,
    A_cusp=229*1091*11471254229291,
    432u^4-v^4=-864 A_cusp^2,
    C: (vXZ-Y^2)^2=u^2 f0(X,Z),
    f0=X^4-8X^3 Z-16X Z^3-4Z^4.

Put k=v/u and choose z with

    P(z)=z^3+k^2 z^2+144z+16k^2=0.

The actual first-step Prym curve from the repository is

    B_z: W^2=v A(x) R(x),
    A(x)=((z-4)x+8)(4x+z+4),
    R(x)=(z+16)x^4+8(z-4)x^3-48x^2+16(z+4)x-4z+64.

Its two rational Weierstrass points are r1=-8/(z-4), r2=-(z+4)/4.
The actual coefficient field is L=Q(z,q,i), degree 24, with R(q)=0 and i^2=-1.
The second-kernel root labels and HSS gluing are those of the earlier global
candidate, with alpha=-1. No primewise re-choice of a kernel is made here.

The old inventory already gives the degree-96 reconstruction field, moving-cusp
node lengths, and a partial archimedean calculation. We do not repeat them.
It explicitly leaves curve models above 17 and 90040339 among its open items.

# Part I. Stress experiment: resolve selected missing places

## 2. Select the q -> 2 branch at two good-source primes

At p=17 and p=90040339, v has order one and u is a unit. Since

    Disc(f0)=-2^14*3^6,

the source reduction Y^4=u^2 f0(X,Z) is smooth at these primes.

The global q coordinate satisfies

    z(q)=-16(q-2)^2(q+1)^2/((q^2+2)(q^2+8q-2)),
    k^2=-z(q)(z(q)^2+144)/(z(q)^2+16).

For m=q-2,

    z=-4m^2/3+O(m^3),  k^2=12m^2+O(m^3).

Thus m has valuation one at the selected unramified coefficient-field places.
The actual HSS central reconstruction scalar has

    sigma=128m^3+O(m^4).

The maximal-order inventory has two residue-degree-two places with this order
three at each rational prime. Their combined normalized place weight is 4/24=1/6.
The other q branches have DIFFERENT valuations and are not included in the
calculation below. In particular we do not declare either entire rational prime
fully resolved.

### The curve-involution twist is not silently erased

The actual quartic is F_chi, with chi=lambda_E/lambda_B and lambda_E=-27i.
The exact expansion gives

    lambda_B/v=-216i m^3+O(m^4).

Since v and m each have valuation one in these arithmetic specializations,
v(chi)=-4 is even. Scaling the x coordinate undoes this twist after, at most,
an unramified unit extension. Such an extension does not alter normalized node
lengths. This is why the raw HSS chart below gives the geometric stable fibre
of this arithmetic candidate. It would be incorrect to treat v as a unit here.

The central reconstruction quadratic is ramified because v(sigma)=3. After
an unramified unit extension it contains s with m=s^2: sqrt(sigma)/m is sqrt(m)
times a unit. This ramification is ALREADY priced in the published field
inventory. We do not add its different to the stress score a second time.

## 3. The special quartic has three ordinary cusps

In the raw HSS equation set x=mX, y=mY, z=Z and divide by m^4. The resulting
family Phi_m is integral at m=0. Its special fibre is

    Phi_0=4*(X^4-2X^2Y^2-(4i/3)X^2YZ-(4/9)X^2Z^2
             +Y^4+(4i/3)Y^3Z).

It is a rational tricuspidal quartic. An explicit invertible linear change

    a=Y-X, b=X+Y, c=-iZ/3

turns Phi_0/4 into

    a^2b^2+a^2c^2+b^2c^2-2abc(a+b+c).

The latter has only the three coordinate vertices as singularities; they are
ordinary cusps. Its normalization is the birational parametrization

    [a:b:c]=[s0^2 t0^2 : t0^2(s0+t0)^2 : s0^2(s0+t0)^2].

The substitution is checked exactly. Birationality can also be seen from the
ratios t0/(s0+t0), s0/(s0+t0): their squares are recovered from a/c and a/b,
and their sum is one. The three cusps in the original coordinates are
[0:0:1], [1:1:0] and [-1:1:0].

## 4. All three actual elliptic-tail equations

Compute Phi_m through order m^3. The higher coefficients cannot affect the
following weight-six terms. At the first cusp put

    m=s^2, X=s^3 x, Y=s^2 y, Z=1.

There are no terms of order less than s^6. The coefficient of s^6 is

    -(16/9)*(x^2-3i y^3-y^2/4-i y/54-1/648).

The cubic in y, including its displayed scalar, has discriminant

    -2^9/3^16.

At the two other cusps use Y=1 and

    Z=s^2 y,
    X= +/- (1+i s^2 y/3) -/+ i s^2/3 + s^3 x.

The small order-m translation is essential; omitting it gives the wrong tail.
Again no terms occur below weight six. Both tails have equation

    16*(x^2-(2i/27)y^3+(2i/27)y)=0,

with cubic discriminant 2^22/3^12. All three tails are smooth at both primes.
The checker derives these expressions from the archived actual HSS parameters,
not from a chosen unrelated tricuspidal family.

### Proper stable-model interpretation

At each of the three disjoint cusp points, take the normalized strict transform
of the weighted blowup with coordinate weights (3,2,1) for the corrected normal
coordinate, tangent coordinate and s. The s-chart gives the displayed smooth
elliptic tail. The unchanged locus gives the rational normalization away from
the cusp preimages. At the overlap, if xi=x_normal/y_tangent and tau=y_tail/x_tail,

    xi*tau=s.

The normalizations at infinity of the smooth elliptic cubics supply these node
charts. This construction is proper; the integral strict transform is torsion
free over the DVR and hence flat. The charts have smooth components and only
these three nodes. The rational central component has three attaching points,
and each elliptic component has one, so the model is stable without additional
contractions. The dual graph is a three-edge tree and the arithmetic genus is
0+1+1+1=3.

This is a geometric proof using the weighted blowup and normalization; the
script checks its exact equations, discriminants and overlap. It is not a Lean
construction of the proper model.

## 5. Newly priced contribution

There are three separating nodes of length one over s, i.e. normalized length
1/2 relative to the unramified coefficient-field place. The selected places have
weight 1/6. Therefore, at each of the two rational primes,

    D1_target,selected(p)=(1/6)*3*(1/2)*log p=(1/4)*log p,
    D0_target,selected(p)=0.

The source is good at both primes. Consequently the selected new boundary term is

    D1_new=(log17+log90040339)/4 = 5.287245420761318...

and its contribution to the exact ordinary score difference is

    -4 D1_new=-log17-log90040339=-21.14898168304527... .

The previously computed +42.49943737915303 moving-cusp boundary improvement is
therefore reduced to +21.35045569610776 before all other costs. This is a
comparison of exact finite contributions, not a completed score. The field
penalty remains the already-priced one; it is not counted twice.

Other branches above 17 and 90040339, fixed 2/3 models, the remaining denominator
charts and rigorous metric errors are still outside this calculation. No
candidate rejection or general BMY conclusion is inferred.

# Part II. Front mechanism: an actual primitive divisor on the actual Prym

## 6. Exact self-Richelot construction

Work first in characteristic zero with

    z(z-4)(z+16)(z^2+144)(z^2-48) != 0,   v != 0.

The actual arithmetic cubic satisfies all these exclusions. Set r^2=z^2+144 and

    G1=A(x),
    G2=((z+16)x^2+4(z-4+r)x+40-2r)/(z+16),
    G3=((z+16)x^2+4(z-4-r)x+40+2r)/(z+16).

Then G2*G3=R/(z+16). Let f=G1G2G3 and define brackets [F,G]=F'G-FG'. Put

    L1=[G2,G3], L2=[G3,G1], L3=[G1,G2],
    Delta=det(the G1,G2,G3 rows in ASCENDING coefficient order 1,x,x^2)
         =4r(z^2+144)/(z+16).

The Richelot curve is Y^2=fhat=L1L2L3/Delta. The coefficient order fixes the sign;
the exact identity is sum G_j(x)L_j(U)=-Delta(x-U)^2.

The explicit dual sextic is

    fhat(x)=2(x-2)(x+1)H_z(x)/(z+16),

where

    H_z=(z^3-16z^2+144z-256)x^4+(32z^2+512)x^3
        +(48z^2+768)x^2-(64z^2+1024)x
        -4z^3-64z^2-576z-1024.

Let E_z=z^2-48 and

    m_z(x)=(2zx+2z+24)/((z-12)x-2z).

The checked global identity is

    ((z-12)x-2z)^6 fhat(m_z(x))=432 E_z^3 f(x).           (R1)

The actual source B_z has W^2=c f(x), c=v(z+16). Replacing G1 by cG1 makes its
actual Richelot dual Y^2=c fhat(x). Thus (R1) produces the same isomorphism for
the actual source, with no untracked square root of c.

Put kappa^2=3E_z. The curve isomorphism psi:B_z -> Bhat_z is

    (x,W) |-> (m_z(x), 12E_z*kappa*W/((z-12)x-2z)^3).

Its induced map on principal Jacobians preserves the principal polarization.
The Richelot map phi:A_z -> Ahat_z has degree four and multiplier two, by the
standard polarized Richelot theorem. These geometric facts are not conclusions
of a point-count comparison.

## 7. Compute the endomorphism, including the differential normalization

For the normalized equations y^2=G1G2G3, Y^2=fhat(U), the actual Richelot
correspondence can be written

    F(x,U)=G2(x)L2(U)+G3(x)L3(U)=0,
    yY=G2(x)L2(U)(x-U).

The standard theorem states that this correspondence induces phi. Its pullback
on the bases (dU/Y,U dU/Y) and (dx/y,x dx/y) is the identity, as follows directly.
For the first basis form, its trace coefficient is the sum of the residues at
the two roots of F of

    -f(x) F_x(x,U) / (G2(x)L2(U)(x-U)F(x,U)) dU.

The other finite residues sum to

    -G1(x)G3'(x)/L2(x) + G3(x)G1'(x)/L2(x) = -1.

There is no residue at infinity. Hence the root sum is 1. Multiplying the
rational differential by U gives the root sum x: the other residues sum to -x
and the infinity residue is still zero. This proves the pullback identity.
Scaling G1 by c scales both the relevant L2 and f by c, so the trace calculation
remains valid for the actual B_z equation.

Define N_z=[[-2z,z-12],[2z+24,2z]]. The curve isomorphism has

    psi^*=-N_z/(2kappa),  N_z^2=6E_z*I.

Therefore e=psi_*^{-1} phi is an ACTUAL endomorphism of A_z with differential

    e^*=-N_z/kappa,   (e^*)^2=2I,   tr(e^*)=0.

In characteristic zero the differential representation of End(A_z) is faithful.
Thus e^2=[2]. Since e has polarization multiplier two, e^dagger e=[2], and
therefore e^dagger=e.

The unordered Richelot partition descends before adjoining r. Indeed r -> -r
exchanges G2,G3, sends (L1,L2,L3) to (-L1,-L3,-L2), and sends Delta to -Delta.
The dual equation stays unchanged. F changes sign, and on F=0 the ordinate
formula may be written

    yY=(G2(x)L2(U)-G3(x)L3(U))(x-U)/2,

which is invariant. Thus phi descends to Q(z), and e is defined over
Q(z,kappa). The nontrivial kappa-conjugation sends e to -e.

We have identified real multiplication by Q(sqrt(2)) on the actual family.
This is not a claim that every genus-two Prym has this endomorphism, nor a claim
that our explicit family or its real multiplication is new to the literature.
It is a newly derived identification needed for this research programme.

## 8. The missing primitive Neron--Severi divisor is now constructed

Take the symmetric theta representative defined by the rational Weierstrass
point r1 on B_z. Define the actual symmetric rational divisor class

    D_e=((1+e)^*Theta-3Theta)/2.                           (R2)

Since e^dagger=e and e^2=2, the Rosati endomorphism associated to (R2) is e.
Also (1+e)(e-1)=1, so 1+e is an automorphism. Put T=(1+e)^*Theta. Then

    Theta^2=2, T^2=2, Theta.T=6,
    Theta.D_e=0, D_e^2=-4.

For example the intersection polynomial is (aTheta+bD_e)^2/2=a^2-2b^2;
this follows from the eigenvalues +/-sqrt(2) and abelian-surface Riemann--Roch.
The explicit displayed pullback ensures this is a rational divisor class,
not merely an abstract Rosati-fixed cohomology vector.

Consequently

    pi_e=-(D_e x D_e)/4

is an algebraic idempotent orthogonal to the theta summand. Its Galois descent
is automatic with rational coefficients: kappa-conjugation changes both factors'
signs, leaving their product unchanged. Symmetric Picard representatives with
the same NS class differ by torsion and agree after rationalization.

This closes the precise missing existential premise of the previous
elliptic-point extraction proposal for THIS family.

## 9. The actual elliptic regulator component and its Galois twist

Let F be a common field of definition of the existing polarized maps
f_X:J(X)->E x A_z, for the source and the replacement. Over F(kappa), set

    j_X=f_X o (P |-> [4P-K_X])=(u_X,v_X),
    Q_e(X)=(1/64)(u_X)_*(v_X^*D_e) in Pic^0(E)_Q.

The degree is zero by the already-established Poincare/polarization calculation:
(j_X)_*[X]=16Theta_{E x A_z}^2, so the degree of its intersection with D_e is
32(Theta.D_e)=0. This uses actual maps, not an independently assigned real
variable standing for a height.

For the previously defined primitive Ceresa half-cycle Z_X, the e component is

    (pi1_E tensor pi_e)_* Z_X
        = -(1/4) p_E^*Q_e(X) . p_Az^*D_e.                (R3)

We have NOT yet evaluated Q_e(source), Q_e(replacement), their difference, or
their Neron--Tate heights. They might vanish or be torsion. No bound for the
whole Ceresa/Gross--Schoen height follows just from (R3).

Write delta_e=3(z^2-48), and epsilon_delta for its quadratic character over F.
Since D_e transforms by epsilon_delta, the rank-ten primitive representation
contains the rank-two summand

    H^1(E) tensor epsilon_delta(-1)
        = H^1(E^(delta_e))(-1),

where the explicit quadratic twist is

    E^(delta_e): y^2=x^3+9delta_e^2*x
                    =x^3+81(z^2-48)^2*x.

This is a concrete Galois/elliptic connection, not a proposed general GSp6
automorphy theorem. The complement has rank eight and is NOT discarded or
silently identified with the earlier Ciani triple tensor motive.

For the actual arithmetic row,

    Norm_Q(z)/Q(delta_e)=110592*(k^4-432)
        =2*(6912*A_cusp/u^2)^2.

Thus delta_e is not square in Q(z). At odd primes >=5 the additional quadratic
is unramified over Q(z): away from u*A_cusp its integral norm is a unit; at cusp
places delta_e has order two by the established cubic stable coordinate; at
p|u the Newton polygon of P has a large root of valuation -2v_p(u), giving
delta_e order -4v_p(u), and two unit roots reducing to +/-4i, giving a unit
value -64 for z^2-48. All these orders are even. Places 2 and 3 are NOT waived.
This observation concerns the endomorphism field, not a replacement for the
already specified reconstruction field or its costs.

# Part III. What the two fronts now test

The back calculation prices a previously unknown stable-reduction cost on the
actual candidate. It weakens that candidate's known finite improvement by
21.148981683..., while leaving the full score unresolved.

The front calculation constructs an extra algebraic divisor and a rank-two
elliptic regulator component on that SAME Prym. It removes the former question
'whether such a primitive divisor exists'. It does not yet remove the next
question 'whether the resulting elliptic point is useful or nonzero'.

The immediate mechanism test is to compute the pullback-pushforward divisor in
(R3) from the actual correspondences, on source and replacement, and determine
its Mordell--Weil class. A zero/torsion answer closes this component; a nonzero
answer supplies an actual independent height to compare. A small Selmer group
would not, by itself, be a real-height upper bound.

The stress continuation is the other q branches at the same two rational primes,
then the remaining fixed/denominator models and one-sided certified metric
bounds. Do not restart old field computations or claim a candidate rejection
from the selected negative contribution alone.

## Verification boundary

`check_stress.py`: 43 exact checks of the actual HSS Taylor coefficients,
tricuspidal normalization, the three weighted tails and discriminants, twist
valuation, overlap and normalized selected arithmetic contribution.

`check_richelot.py`: 29 exact checks of the actual quadratic partition,
Richelot dual, sign conventions, global curve isomorphism, differential algebra,
descent symmetry, specialization exclusions, and endomorphism-field norm.

The 72 checks do not certify proper schemes, Jacobian constructions, Rosati or
Chow theory in Lean. The note gives the geometric arguments and states the
external theorems used. No new Lean run, repository modification, full BMY row,
computed elliptic regulator point, or general contact bound is claimed.

References and source URLs are listed in SOURCES.md; SHA256 hashes of all
shipped inputs/scripts/results are in MANIFEST.json.
