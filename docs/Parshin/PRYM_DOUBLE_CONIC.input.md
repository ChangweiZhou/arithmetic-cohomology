# Genus-three double-conic pencil: a global fixed-family closure

Date: 7 October 2026. Repository checkpoint inspected: `80348b2e7ba913a30bfb75cb2990091c82a51bc6`, branch `codex/parshin-ramification`.

## 0. Status and purpose

This is a new paper-level fixed-family calculation, with exact symbolic polynomial checks. It is **not** a Lean receipt, a repository modification, or a proof of a uniform inequality on all of M_3.

The latest Codex work constructs the correlated packet and proves, from individual arithmetic RR inputs,

    Cbar = B - Rtot/12,
    12 Cbar = 7 W - 5 D,
    deg C = 756 Cbar = 441 W - 315 D.

It also shows why merely replacing Petri by chi_18 does not remove the interior cost. We therefore do not propose a new formal rearrangement. We test an explicit genus-three family in which the interior hyperelliptic contact can grow without bound but is controlled by other finite places.

Under the SAME KIND of fixed all-place comparison, metric and arithmetic-Noether realization inputs retained by the Frey/AllPrime calculations, the result is

    D(C_n) = 26 log n + O(1),
    Hyp(C_n) = log n + O(1),
    h_Hodge(C_n) = 3 log n + O(1),
    W(C_n) = 10 log n + O(1),
    W(C_n) - (5/13) D(C_n) = O(1),
    Cbar(C_n) = -5 log n + O(1).

Here n runs over integers n >= 12. W is normalized stable Arakelov self-intersection; D is the normalized FULL stable nodal discriminant. Neither D nor any polynomial value is replaced by its radical. Constants depend on this fixed family and its integral comparison model, not on n. They are not numerically evaluated.

The finite geometry is given explicitly below. The fixed proper integral comparison model, actual cohomological/metric realization, and arithmetic Noether theorem remain named geometric inputs. The verifier does not establish these inputs.

## 1. The pencil

Use homogeneous coordinates X,Y,Z and set

    q = X Z - Y^2,
    f = X^4 + Y^4 + Z^4 + X^3 Y + 2 X Y Z^2 + 3 Y Z^3 + Y^3 Z.

On the finite parameter chart, construct the weighted complete intersection in P(1,1,1,2):

    q = s w,
    w^2 = f.

For s != 0 this is the plane quartic

    q^2 - s^2 f = 0.

At s=0 it is the double cover of the smooth conic q=0 branched along f=0. In the parametrization (X,Y,Z)=(a^2,ab,b^2), the branch octavic is

    a^8 + a^7 b + a^4 b^4 + 3 a^3 b^5 + 3 a b^7 + b^8.

Its dehomogenization has degree eight and gcd with its derivative equal to one. Thus the central cover is smooth of genus three: Riemann-Hurwitz gives 2g-2 = 2(-2)+8=4.

At infinity put r=1/s and use the plane chart

    f - r^2 q^2 = 0.

The limiting quartic f=0 is smooth. The two models glue on s != 0 by w=q/s. The weighted family avoids the singular weighted-projective vertex because w^2=f rules out a point with X=Y=Z=0. Complete-intersection flatness, residue adjunction and the Jacobian criterion give the classical geometric interpretation of these equations.

This displayed equation has mixed monomials and is not in the previously used even Ciani presentation. No elliptic quotient or Jacobian splitting is used. We do NOT claim to have proved that it has trivial geometric automorphism group or no hidden elliptic quotients.

## 2. Exact singular-fiber calculation

Dehomogenize at Z=1; write x,y for X,Y. Then

    q=x-y^2,
    f=x^4+y^4+1+x^3 y+2xy+3y+y^3.

Put T=s^2. Away from q f=0, singular members of q^2-T f=0 occur at critical points of q^2/f. Define

    A=2f-q f_x,
    C=f_y+2y f_x.

The y-gradient numerator satisfies the exact relation

    2q_y f-q f_y = -2y A-q C.

Thus A=C=0 is equivalent to criticality when q and f are nonzero. At a base point q=f=0 with T!=0, smoothness of f prevents a singularity.

Over Q, the ideal (A,C) has shape (x-a(y),r(y)), with a(y) rational polynomial and

    r(y) = 175 y^13 + 3448 y^12 + 16478 y^11 + 97536 y^10
           + 48572 y^9 + 125790 y^8 - 317287 y^7 - 705074 y^6
           - 527409 y^5 - 216190 y^4 - 57129 y^3 - 1974 y^2 - 5340 y.

The complete a(y) and linear subresultant are in verification.json. The resultant of A,C in x is -r(y). Its last linear subresultant has leading coefficient prime to r; reduction of that subresultant recovers x=a(y). Substitution of a(y) satisfies both original equations modulo r. These data permit checking both directions of the shape description, rather than merely testing generated points.

The exact checks give

    gcd(r,r')=1,
    gcd(r, q mod (A,C))=1,
    gcd(r, f mod (A,C))=1,
    gcd(r, det Jac(A,C) mod (A,C))=1.

There are therefore thirteen distinct critical points and they are nondegenerate. Indeed the change from (A,C) to the gradient of q^2/f has determinant -q^3/f^4 at a critical point, so the Hessian is nonsingular there. Multiplication by the critical value T=q^2/f in the thirteen-dimensional quotient algebra has characteristic polynomial, up to positive primitive scalar,

    p(T) = 2828747310552448 T^13
       - 20009455668614720 T^12
       + 63494991978533440 T^11
       - 121297424613650544 T^10
       + 155765763030085950 T^9
       - 136315883361645463 T^8
       + 71110185573995928 T^7
       - 5303462174816827 T^6
       - 21890845603605752 T^5
       + 15117350116823568 T^4
       - 2981093959624832 T^3
       - 1138158627230208 T^2
       + 751527389511680 T
       - 131769647919104.

It has degree thirteen, nonzero constant term and gcd(p,p')=1. Consequently the critical values are nonzero and pairwise distinct: each singular member at T!=0 has just one node. For example one value is T=1/2, corresponding to x=-1,y=0.

There are no further singular points at Z=0. On Y=1 the Z-derivative is -2x-T. Substituting T=-2x in the X and Y derivatives gives polynomials with gcd one; explicitly the possible X-derivative roots x=0,-3/4 do not annul the Y derivative. At Y=0 the X derivative is -4T X^3. The limiting quartic f is smooth both affinely and at infinity; f_Z|Z=0=Y^3 is a useful quick check.

Since s -> T=s^2 is unramified at the thirteen nonzero critical values, the stable family over P^1_s has precisely twenty-six reduced nodal parameter values. A plane quartic with only one ordinary node is irreducible: a decomposition into degrees (1,3) or (2,2) would require at least three or four intersection multiplicities, and concentrating them at one point is incompatible with an ordinary node. Thus all these nodes are nonseparating.

Define

    P(s)=p(s^2).

The characteristic-zero pullback of the stable boundary is the Cartier pair (O(26), P_hom); it has no point at 0 or infinity. The geometric interpretation of the polynomial and node charts is required, not inferred from polynomial degree alone.

As an independent normalization check, the ternary quartic discriminant has total coefficient degree 27: the three cubic partial resultants have multidegree (9,9,9). Since f is smooth, Disc(q^2-Tf) has degree exactly 27 in T. The thirteen other zeros are simple, and it has no other singular members. Therefore for a fixed nonzero rational scalar c,

    Disc(q^2-T f) = c T^14 p(T),
    Disc(q^2-s^2 f) = c s^28 P(s).

The scalar is NOT computed here, and is NOT declared a unit at every prime. It belongs to the fixed exceptional-prime normalization data. The s^28 factor is a plane-model degeneration to a double conic, not twenty-eight stable nodes: the weighted model is smooth at s=0.

## 3. Integral cohomological frames and the Petri section

On the finite s-chart weighted residue adjunction gives omega=O(1), with Hodge basis X,Y,Z. Its degree-two part has basis

    X^2, XY, Y^2, YZ, Z^2, w,

using XZ=Y^2+s w. The ordinary Petri multiplication matrix has its first five identity columns and last column Y^2+s w. An integral unit column operation gives

    diag(1,1,1,1,1,s).

It follows directly that its determinant is s and its special rank is five. On the finite chart the Petri divisor is [0]. At every smooth plane quartic it is a unit, and at an irreducible one-node plane quartic the same canonical-ring computation gives an isomorphism. There is no Petri zero at infinity.

To fix global line degrees rather than guess from a class, eliminate w in the weighted residue. Up to a fixed sign the finite relative differential frame is

    sigma_finite = s^-1 sigma_infinity = r sigma_infinity.

Squaring, five finite quadratic generators have transition r^2. The sixth generator w=q/s=r q has transition r^3. The remaining quadratic coordinate change has determinant a unit. Thus

    det f_*omega = O(3),
    det f_*omega^2 = O(13),
    Petri = O(13-4*3)=O(1), with canonical section of divisor [0].

This is consistent with the algebraic Noether/Petri class identities:

    deg lambda=3, deg Delta=26,
    deg <omega,omega>=12*3-26=10,
    13*3-26=13,
    9*3-26=1.

Use the actual residue frames and canonical-ring generators to instantiate these statements in Lean. The numbers alone do not produce the sheaf comparison.

## 4. The exact all-place hypothesis and why the error is uniform

For arithmetic specialization, make explicit the same kind of input as AllPrime:

(AP) On ONE fixed proper normal integral comparison model (possibly after a fixed finite stable-moduli cover), there is an actual stable family and comparisons of its boundary, hyperelliptic/Petri, and Hodge determinant pairs with the pullbacks of

    (O(26),P_hom), (O(1), section s), O(3),

respectively. These comparisons agree over the entire characteristic-zero base, including all nodal parameters and 0 and infinity. Their remaining divisor discrepancies are finitely supported vertical Cartier divisors. The relevant arithmetic traits lift after finite extension. Metrics on the Hodge line are the actual prescribed Hodge metrics, and the stable invariants are normalized by extension degree.

This is a geometric construction obligation, not a final inequality or an arbitrary collection of n-dependent error constants. Its existence has not been constructed by the present script or by a new Lean theorem. Proper stable-moduli comparison is the standard realization input already used by the earlier AllPrime and transition work.

Here is the exact bound once AP is supplied. For a fixed vertical discrepancy Z, write its coefficients over p as a_j and the coefficients of the entire p-fiber as m_j>0. Choose c_p with |a_j|<=c_p m_j for all j. Normality and the divisor coefficient criterion give

    -c_p F_p <= Z <= c_p F_p.

Pulling back along an arithmetic trait of ramification index e gives |ord Z|<=c_p e. After weighting by residue degree, dividing by the extension degree d and summing, the identity sum e_w f_w=d yields a total error bounded by

    sum_p c_p log p.

It is independent of n and of the particular stable-reduction extension. This includes p=2 in the fixed data; it does not treat dyadic root charts as tame. If AP is not supplied, this O(1) assertion cannot be claimed from good-prime calculations alone.

Consequently AP gives

    D_n = log |P(n)| + epsilon_D(n),   |epsilon_D|<=C_D,
    Hyp_n = log n + epsilon_I(n),     |epsilon_I|<=C_I,
    0<=D_1,n<=C_1.

The last assertion uses absence of separating boundary on the characteristic-zero family; the separating divisor discrepancy is therefore vertical on the fixed comparison model. D_0,n = D_n-D_1,n.

## 5. Uniform parameter growth and the archimedean compact chart

Let a be the positive leading coefficient of p. Every other coefficient has absolute value at most 56a. For T>=128,

    |p(T)/(a T^13)-1| <= 56/(T-1) <=56/127<1/2.

For every integer n>=12 this yields

    (a/2)n^26 <= P(n) <= (3a/2)n^26.

Therefore

    log |P(n)| = 26 log n + O(1).

This is the essential arithmetic coercivity, not merely the existence of a common parameter. The residual boundary polynomial has enough degree and cannot become small on the specified tail.

At infinity use r=1/n. The family f-r^2 q^2=0 remains smooth on the compact real interval 0<=r<=1/12: the previous root bound excludes all singular values there, and f is smooth at r=0. Every fiber on this interval is a smooth plane quartic, hence nonhyperelliptic. Consequently actual Hodge Gram matrices, delta_F, and the norm of the primitive chi'_18 section are continuous, and the relevant positive quantities have positive minima on this compact image. This compactness statement requires the standard smooth-family analytic realization; it is not an assertion about rational parameter heights.

Because the global Hodge line is O(3), evaluation at [1:n] with its actual integral lattice gives

    h_Hodge(C_n) = 3 log n + O(1).

One way to see the sign is to use the infinity frame: it is n^3 times the finite frame, has bounded positive Hodge norm, and contributes a finite common-section order 3 log n on the standard O(3) model. AP controls the difference from the stable Hodge lattice. The finite and infinite terms refer to that SAME section. Independent local-frame choices are not used.

## 6. Closure by two independent existing consumers

### A. Arithmetic Noether

In the project's stable normalization, numerical arithmetic Noether is

    12 h_Hodge = W + D + delta_F + c_3

with a fixed genus constant (or the equivalent convention with that constant moved). Delta_F is bounded on the compact smooth tail, so AP and the growth above give

    D_n =26 log n + O(1),
    W_n =36 log n -26 log n + O(1) =10 log n + O(1).

Thus

    W_n <= (5/13)D_n + C,
    |W_n-(5/13)D_n|<=C',
    W_n/D_n -> 5/13.

The constants do not depend on n. They are not explicit numerical constants. This is conditional on the geometric/AP/metric/Noether realization, not on the desired W or D bounds.

### B. Horikawa common-section identity

The already-derived project identity is

    W = D_0/3 +3D_1 +(4/3)Hyp +Phi_infinity.

The same compact smooth nonhyperelliptic tail bounds Phi_infinity. Hence

    W = (26/3)log n +(4/3)log n + O(1)=10 log n+O(1).

This independently recovers the Noether calculation and checks the Petri contribution. The interior hyperelliptic cost is not discarded: it is explicitly equal to log n+O(1).

If |D-26 log n|<=C_D, |Hyp-log n|<=C_I, D_1<=C_1 and |Phi|<=C_Phi, then an explicit symbolic error budget is

    |W-(5/13)D| <= (2/39)C_D +(8/3)C_1 +(4/3)C_I+C_Phi.

Indeed subtracting 5D/13 from the Horikawa identity gives

    W-5D/13 = -(2/39)D +(8/3)D_1 +(4/3)Hyp+Phi,

and the log n coefficient is zero.

## 7. Test the exact corrected packet, not a torsion fragment

Under the individual actual arithmetic RR realizations in the new package,

    Cbar=(7W-5D)/12,
    deg C=756 Cbar=441W-315D.

The family calculation therefore gives

    Cbar(C_n)=-5 log n+O(1),
    deg C(C_n)=-3780 log n+O(1).

It passes the desired inequality Cbar <=4D/3+7H/12 very comfortably. This conclusion does not assume a lower bound for raw partition functions or ignore a divergent spectral correction. It uses the completely corrected invariant supplied by Codex.

At the algebraic parameter-line level the same consistency check reads

    deg C=441*10-315*26=-3780,
    deg(Petri^588 Delta^-168)=588-168*26=-3780.

The universal genus constant and metric discrepancy remain fixed contributions on this fixed tail; they are not declared zero by a Picard-class identity.

## 8. An explicit growing interior order at a good prime

The verifier checks all the needed smoothness/critical-point conditions modulo 101. In particular,

    P(0) = 94 mod 101,

and the branch octavic is squarefree modulo 101. Thus the weighted model at s=0 is smooth over F_101, and the Petri matrix remains diag(1,1,1,1,1,s).

Take n=101^m with m>=1. Then locally at 101,

    D_101(C_n)=0,
    Hyp_101(C_n)=m log 101.

The second equality follows from the actual Petri cokernel length m and good smooth reduction, using the standard geometric Petri-divisor identification. It is not a node multiplicity. Also

    P(101^m) = P(0) mod 101

is a 101-adic unit. Meanwhile all-place comparison and growth give

    D_away_from_101(C_n)=26m log101+O(1).

Thus arbitrarily large smooth hyperelliptic contact at one prime does NOT defeat the global inequality: the same global parameter forces large nodal mass at other primes. This is precisely the global mechanism that a placewise-only diagnosis would miss.

More generally gcd(n,P(n)) divides the fixed integer P(0). This follows by reducing P(n) modulo n; outside that finite set, the primes producing hyperelliptic contact and residual nodal bad reduction are disjoint.

## 9. Acceptance boundary and next Codex task

New here: explicit nonspecialized pencil equations; exact thirteen-critical-value and twenty-six-node calculation; residue-frame degrees 3 and 13; a common Petri section of degree one; global parameter coercivity; and the conditional 5/13 upper/limiting slope with complete correlated-packet accounting.

Not new or not established here: a universal M_3 bound; root-stack realization; actual geometric RR formalization; an all-place comparison model without the AP construction; a numerical bound for the fixed arithmetic constants; trivial automorphism group; an all-strata analytic theorem; any radical/conductor/abc consequence; or a Lean proof of the new pencil calculation.

Next focused task:

1. Preserve the existing consumers; add the explicit finite-chart canonical-ring and residue-frame comparisons for this pencil.
2. Turn the elimination, unit Jacobian, infinity and p=101 certificates into ordinary Lean polynomial identities. Do not treat SymPy as a proof oracle.
3. Instantiate a fixed-model AllPrime interface for the divisor PAIRS (O(26),P_hom) and (O(1),s), and the Hodge line O(3). The section and its transition law are mandatory.
4. Compose the already available Noether/Horikawa and correlated-packet consumers with the proved polynomial growth. The final 5/13 bound, Hodge height 3 log n, and discriminant comparison must not be stored as desired conclusions in an input structure.

Priority is a substantive actual-family producer, not another 26/10/5/13 scalar lemma package.

## 10. Source/provenance register

- Live GitHub branch and commit: `80348b2e7ba913a30bfb75cb2990091c82a51bc6`.
- `docs/Parshin/PRYM_CORRELATED_PACKET.md` and `PrymCorrelatedPacket/CorrelatedLedger.lean`: complete remainder cancellation and root-independent corrected target.
- `docs/Parshin/PRYM_MECHANISM_AUDIT.md`: modular presentation is not a new bound; scope of theta and Plucker tests.
- `docs/Parshin/HORIKAWA_DEFECT.md`: intrinsic Petri/hyperelliptic/common modular section ledger and metric conventions.
- `docs/Parshin/ALL_PRIME.md`: fixed vertical Cartier discrepancy domination; actual integral comparison remains a geometric input.
- Robin de Jong, *On the height of Gross-Schoen cycles in genus three*, sections 8–9, especially Propositions 9.1–9.6: standard primitive modular/Petri divisor inputs. The displayed family computations above do not replace those geometric theorems.

The neighboring script `verify_double_conic.py` and JSON contain 56 passing exact symbolic checks. Several checks concern scalar bookkeeping and are not independent geometric theorems. The JSON exposes the exact elimination polynomials and scope limitations. No new Lean compilation was run for this delivery.
