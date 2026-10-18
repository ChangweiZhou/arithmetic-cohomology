# A depth-two packet beyond the one-step quarter obstruction

## 0. Scope and provenance

Reviewed live repository: ChangweiZhou/arithmetic-cohomology,
`codex/parshin-branch@c8adbeadd56b1267f3ff7c4771bab9dd1bc3b411`.

The immediate inputs are:

- `30c6281b8993ef6aca131bb85d93bfdd6653c4d0`: the preceding modular/inertia/power-stress formalization.
- Claude's `31a209e85b3a550a217a8083bf7dafc82d6874bd`: binary one-step kernel model.
- `c8adbead`: its formalization and corrected thickness-priced implications.

Claude's binary quarter theorem is not contradicted. It concerns maximal
isotropic subgroups of A[2]. The new construction is in A[4] and specifically
does NOT follow the earlier split-first route.

The new result is a paper-level geometric proposition plus exact finite
module calculations. It is not an explicit equation for a new global curve,
a new Lean theorem, an evaluated reconstruction field, or a BMY score. The
actual source cusp models and their norm/pullback polarization interpretations
are the same geometric inputs as in the preceding project. The explicit
quotient invariant calculations are independently repeated below.

## 1. What Claude's work establishes

The binary model uses an isotropic plane I from the fixed elliptic factor,
W=I-perp, four order-three cusp rotations, and the nonidentity infinity shear.
The product relation is g1*g2*g3*g4=s, not identity. The formalization proves
that every orbit of the 135 binary Lagrangians has split fraction at least 1/4,
with sharpness, within that model. Its identification with actual monodromy
remains a separate geometric step in the source.

The formalization also makes two essential corrections to the supplied note:
a lower field-cost bound cannot prove a positive score lower bound; and
fixed-place proximity sublinearity does not prove sublinearity of the moving
prime-excess quantity E(w). Neither gap is suppressed here.

We do not select arbitrary lifts of those 32 matrices and declare them to be
actual mod-four monodromy. Instead, we define an intrinsic packet that works
for EVERY possible cusp-tail plane compatible with the fixed elliptic factor.
This removes dependence on choosing a particular global lift tuple.

## 2. The actual source geometry used by the construction

The source family is

    C_k: (kXZ-Y^2)^2=(X^2+2Z^2)(X^2-8XZ-2Z^2).

It has the fixed ramified degree-two elliptic quotient E_i with j=1728.
For A=J(C_k), the pullback E_i -> A is injective and the principal polarization
restricts to degree two on E_i. We denote the resulting primitive homology
sublattice by U. These facts follow from the degree-two norm/pullback relation
and ramification; they are not conclusions from a torsion point count.

At a characteristic-zero cusp the stable fibre is M_beta union E_0, with
j(E_0)=0 and

    M_beta: y^2=8 beta x^6+4x^4+(2/3)(beta-2)x^2+2(3-beta)/27,
    beta^2-2beta-2=0.

The two involutions give elliptic quotients with coordinates (x^2,y) and
(x^2,xy). Their j-invariants are 1728 and 0. The checker verifies these
identities and nonzero sextic discriminant in Q[beta]/(beta^2-2beta-2).

Consequently the cusp ppav is

    A_cusp=J(M_beta) x E_0.

Inside J(M_beta), the two elliptic subvarieties E_i and E_b (j(E_b)=0)
are orthogonal and have induced polarization degree two. They meet in their
common full two-torsion subgroup, of order four. The elliptic tail E_t has
polarization degree one and is orthogonal to the whole genus-two factor.

The j=1728 and j=0 elliptic curves are not geometrically isogenous: their
rational CM fields differ. The j=0 isotypic abelian surface is exactly
E_b x E_t, with product polarization of degrees (2,1).

The fixed source quotient specializes into J(M_beta), not into the j=0 tail,
so its U is the E_i factor above. This identifies the SAME distinguished
elliptic sublattice at every cusp.

## 3. Integral normal form and the mod-four packet

Let Lambda be a rank-six unimodular symplectic lattice, with basis

    e1,f1,e2,f2,e3,f3,    <ei,fi>=1.

A primitive rank-two sublattice whose restricted form is 2J admits the
normal form

    U=<e1, 2f1+e2>.

For example choose its first primitive generator as e1; its second has
pairing two with e1 and a primitive component in the remaining symplectic
lattice. Symplectic basis extension gives the displayed form. This is the
ordinary elementary-divisor/symplectic-basis argument, not a claimed new
monodromy theorem.

Its integral perpendicular is

    W=<e1+2f2, e2, e3, f3>,

with alternating form diag(-2J,J). Reduce both lattices modulo four. The
radical of W/2W is the binary plane I=U mod2.

Every rank-two unimodular symplectic direct summand V of W mod4 projects
isomorphically onto <e3,f3> modulo four. It is therefore the graph of a
2-by-2 matrix over Z/4. Explicitly it has basis

    x=e3+a(e1+2f2)+b e2,
    y=f3+c(e1+2f2)+d e2,       a,b,c,d in Z/4.

Its pairing is 1-2ad+2bc, always a unit. There are exactly 4^4=256 planes.
These exhaust the possible unimodular cusp-tail planes compatible with U.

Define P(U) to consist of subgroups K of Lambda/4Lambda satisfying:

1. K is a free rank-three Lagrangian over Z/4, hence has order 64.
2. |K intersect (U mod4)|=2.
3. |K intersect V|<=2 for EVERY one of the 256 planes above.

These conditions are intrinsic to the symplectic module and the embedded U.
Every symplectic similitude preserving U preserves P(U). In particular the
packet is preserved by geometric monodromy and arithmetic Galois action
when U comes from the fixed elliptic quotient. No basis is chosen separately
at different cusps.

### An explicit member, with a hand-verifiable witness

Take

    K_* = < f1, e2+2e3, 2f2+f3 > mod4.

Its generators are free and their pairings vanish modulo four (the only
nonzero integer cross-pairing is 2+2=4). It has 64 elements. Its intersection
with U is {0,2e2}.

A vector of K_* has coordinates

    (0,r,s,2t,2s,t).

A vector in a graph plane V has coordinates

    (A,0,B,2A,x,y),  A=ax+cy, B=bx+dy.

An intersection forces r=A=0, y=t, 2t=0 and x=2B. Since x and y are even,
B is even, so x=0. There are at most the two choices y=0,2. Therefore
|K_* intersect V|<=2 for EVERY graph plane, proving P(U) is nonempty without
relying on a numerical orbit search.

## 4. Exact enumeration and the correct first step

The checker independently enumerates all binary isotropic rank-three row
spaces: there are 135. In a pivot chart, a lift has nine binary correction
variables and three alternating-form equations. The checker enumerates all
512 corrections and retains exactly 64 isotropic lifts in each chart.
Hence there are

    135*64=8640

free mod-four Lagrangians.

Of these, 648 fail every inherited plane-splitting test. This naive set is
NOT automatically a set of indecomposable quotients: 36 of its elements
have a principal elliptic factor in the explicit CM cusp model. The stronger
condition involving U is essential.

The intrinsic packet P(U) has exactly

    576 = 36*16

members. It lies over exactly the 36 first-step binary kernels whose
intersection with I has dimension one, with sixteen good free lifts above
each one. This is independently checked by direct subgroup intersections,
not inferred from the desired number.

For a free K, the first step in a multiplier-four isogeny is K1=2K, and the
remaining step is K/K1 on A/K1. Thus both maps have degree eight.
For the packet, K1 meets E_i[2] in ONE line. The image of E_i after that first
step still has induced polarization degree two: it is NOT split off as a
principally polarized elliptic factor.

This differs from the old split-first construction, which deliberately
contained all E_i[2] in the first kernel and therefore split E_i off. For
the old final degree-64 map the restriction to E_i has degree four; its
kernel intersection with E_i[4] has order four. Such kernels do not belong
to this packet. The earlier quarter obstruction for that route is untouched.

## 5. Actual indecomposability at a source cusp

A subgroup avoiding the inherited product splitting need not give a smooth
curve. We prove the stronger assertion for P(U).

Let phi:A_cusp -> A'=A_cusp/K be the principally polarized quotient, so

    phi^* lambda' = 4 lambda.

For any elliptic subvariety F of A_cusp, let d_F be its original induced
polarization degree, and r_F=|K intersect F[4]|. On its image F' in A',

    d'_F = 4 d_F/r_F.                                     (5.1)

Every elliptic subvariety of A' arises this way by taking the identity
component of its preimage. Since a ppav of dimension three is decomposable
iff it contains a principally polarized elliptic subvariety, it is enough
to exclude d'_F=1 in all cases.

### 5.1 The nonisogenous j=1728 factor

There are no homomorphisms between the j=1728 and j=0 isotypic pieces.
Thus the only elliptic subvariety in the j=1728 isotypic piece is E_i itself.
It has d_F=2 and r_F=2 by the packet definition, so d'_F=4.

### 5.2 The two pure j=0 factors

For the tail E_t, its 4-torsion is one of the allowed graph planes. The
packet condition gives r_t<=2, so d'_t=4/r_t>=2.

For the genus-two elliptic factor E_b, d_b=2. A subgroup of E_b[4] of order
at least eight contains E_b[2]. Under the actual genus-two gluing,
E_b[2]=E_i[2] as subgroups of A_cusp. Therefore r_b>=8 would force
|K intersect E_i[4]|>=4, contradicting the packet condition. Hence r_b<=4
and d'_b=8/r_b>=2.

### 5.3 All mixed j=0 directions: the inert-prime mechanism

Over the algebraic closure E_b and E_t are isomorphic to the elliptic curve
with endomorphism ring O=Z[zeta_3]. This ring is Euclidean, in particular a
PID, and 2 is inert: O/2O=F4.

Every elliptic subvariety in E_b x E_t is the image of a primitive vector
(alpha,beta) in O^2. Its polarization degree for diag(2,1) is

    d(alpha,beta)=2 N(alpha)+N(beta).

For a mixed direction alpha*beta !=0 this integer has a nontrivial odd factor:

- If beta is not divisible by 2, N(beta) is odd, so d is odd and at least 3.
- If beta is divisible by 2, primitivity forces alpha not divisible by 2.
  Then d is 2 modulo 4 and at least 6.

Thus d is NEVER a power of two in a mixed direction. Formula (5.1) divides
4d only by a power of two, so it cannot become one.

This is the reason higher torsion can help here: the Eisenstein CM factor
and the polarization degrees (2,1) prevent a hidden mixed elliptic factor
from becoming principal under the chosen 2-power quotient.

### Proposition

For every K in P(U), the polarized quotient A_cusp/K is geometrically
indecomposable. This holds at ALL four characteristic-zero cusps of the
actual source, with the same globally chosen K.

The argument does not require identifying a chosen mod-four lift of
Claude's binary generators with the actual monodromy. It uses the fixed
elliptic subvariety, the already constructed actual cusp components, and
an invariant condition that treats every compatible tail plane.

### Independent finite control of hidden elliptic factors

The checker also verifies the assertion in the explicit CM lattice model.
For the j=0 isotypic surface use coordinates (a,b,c,d) on W and the CM
operator R with R^2-R+1=0. Its positive form is

    n=2(a^2-ab+b^2)+c^2+cd+d^2.

For the target lattice Lambda'=Lambda+(1/4)K with form 4J, a principally
polarized elliptic lattice has a shortest vector satisfying n<=4. This
follows from the two-dimensional lattice Hermite bound. There are sixty
nonzero integer vectors to check and eight rational CM lines. The code
saturates each line, computes its intersection with K, and verifies its
induced polarization degree is never one for any of the 576 packet kernels.
This is an independent check; the inertness argument above is the written
proof and does not rely on the finite Hermite screening.

## 6. Globalize the packet: a genuine compatible family, not four local choices

On the smooth source-parameter open, A[4] and E_i[4] are finite etale. The
intrinsically defined packet is therefore a finite etale cover of rank 576.
Choose any connected component. It dominates the source open and carries a
single universal K, not a separately optimized kernel at each prime.

The quotient A/K is an actual principally polarized abelian scheme on this
cover. After the same type of finite stable base extension already used in
the project, the source Jacobian extends as an abelian scheme at its
compact-type cusps, and the prime-to-characteristic kernel extends there.
The proposition proves the target special ppav is indecomposable at every
cusp. The generic ppav is consequently indecomposable too, since the
product locus is closed.

Over an algebraic closure, an indecomposable ppav of dimension three is the
Jacobian of a smooth genus-three curve (Oort--Ueno). Over the function field,
there can be a quadratic Serre obstruction. After a finite extension there
is a curve, and its stable model has smooth special fibre at each old cusp:
a nonseparating node would make the Jacobian nonproper, and a separating
node would make its principal polarization decomposable.

Thus the construction gives, at paper level, a compatible multiplier-four
family for which the old four-cusp separating fraction is

    f_cusp=0.                                             (6.1)

This is a geometric existence result. It does NOT give an explicit new
plane-quartic equation, establish that the generic target is nonhyperelliptic,
compute its reconstruction square class, bound its stable-field discriminant,
or determine its other degeneration fibres.

The characteristic-zero statement spreads outside some finite exceptional
set of arithmetic primes. It is not a statement at every p>=5: reductions
of CM factors and possible additional decompositions at exceptional primes
must be allowed. The finite exceptional set is not computed here.

## 7. What remains in the arithmetic squeeze

Claude's f>=1/4 bound and rho>=6/5 consequence concern ONE degree-eight step
under the displayed ledger hypotheses. They cannot be applied to the final
quotient of this two-step packet. Conversely, (6.1) does not imply rho<1 or
an absolute positive BMY score.

In the source's thickness-priced notation, removing f changes the UPPER gate
for the retained score to

    S <= ell+2E -4 V H -3 sigma H + errors.

That remains an upper bound. A positive right side is not a lower-bound
construction. The new V (other separating fibres), reconstruction sigma cost,
and complete upper field account remain uncomputed.

Even locally the kernel cover need not be unramified. A standard order-six
cusp transformation on e3,f3 has action on the whole 576-element packet
consisting of 96 cycles of length three and 48 cycles of length six. The
checker verifies this module fact. It does not identify a complete global
monodromy tuple or the field of moduli of the new quotient. It is a direct
warning that zero splitting is not zero extension cost.

This iteration claims no upper bound for the prime-excess E(w), no new
uniform estimate for square parts, and no value for the Ceresa coefficient c.
The former full-field obstruction applies to the old geometric targets;
it cannot be transferred to these different targets without a new descent
and inertia calculation.

The decisive next calculations are on this new packet: the k=0 fibre, then
reconstruction and the complete boundary/contact divisor. If the generic
curve is shown nonhyperelliptic, the old Petri degree identity still applies.
On a parameter cover of degree d over the source k-line it reads

    deg H_new+deg D0_new+3 deg D1_new=3d.

The original cusp contribution is absent, but remaining contributions cannot
be discarded. The identity is an accounting check, not an independently
proved BMY saving.

## 8. Verification boundary

`check_packet.py` enumerates all 8640 free mod-four kernels and all 256
compatible tail planes, finds the 576-element invariant packet, and
independently checks the explicit kernel by direct finite sets. It repeats
the actual cusp quotient j-invariants and supplies the independent CM-line
polarization screen. It also checks the local order-six cycle counts.
All linear algebra is exact small-integer arithmetic; no floating-point
rank or determinant test is used.

The existence and count are not 576 reconstructed global curve equations.
The geometric globalization and indecomposability arguments are written
above with their standard inputs. No Lean invocation, repository mutation,
new maximal-order field computation or full arithmetic stress row is claimed.
