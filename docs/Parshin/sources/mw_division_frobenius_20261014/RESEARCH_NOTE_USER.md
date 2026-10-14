# Double squeeze: Mordell–Weil division, fixed-place concentration, and a twist-aware Frobenius test

## 0. Scope, source state, and the distinction between proof and computation

Reviewed arithmetic-cohomology branch: `codex/parshin-branch` at
`5363f202ecd89d80c015873873e1658f9ce5d504` (14 October 2026).
Its KummerStrictLoss package reports 101 named Lean theorems and 236 audited
kernel declarations. It proves the stated algebra/valuation consequences and
retains the actual stable-model, local-height, analytic, and cycle inputs.
No new Lean run or repository modification was made in this iteration.

This note has two new research outputs.

* A GLOBAL mechanism for the actual fixed elliptic parameter streams: divide
  points in their Mordell–Weil group before applying Roth–Ridout. It makes
  proximity to any fixed finite collection of algebraic targets, at any fixed
  finite collection of places, sublinear in parameter height. Applied to the
  prior stable-chart inequality, it removes the previous bounded-exceptional-
  cost and fixed-real-chamber restrictions on those streams. The resulting
  switch comparison has leading coefficient at most -1/3.
* An exact finite-field test of the remaining signed cycle normalization.
  Keeping the ordered-Prym quadratic character makes all 38 tested ordinary,
  irreducible specializations agree with the candidate coefficient c=2.
  This is NOT a proof of c=2 or of the missing geometric specialization map.

The first result is a paper-level application of classical elliptic
Diophantine approximation, with a proof of the multiplication argument below.
It is not a new proof of Roth or Ridout, and has ineffective constants. The
second result is exact finite arithmetic. Neither result is a general BMY
inequality, a completed finite stress score, or an evaluated Ceresa regulator.

The old repo already has a Roth-based fixed-pencil package
`docs/Parshin/PrymRothSlope/FORMALIZATION.md`. It uses exponent 2+epsilon for
rational approximation on the parameter line. The extra step here is the
m^{-2} improvement supplied by division on the FIXED elliptic parameter curve.
It would be misleading to advertise the approximation theorem itself as new.

## 1. Objects and previously obtained input

The source curve is

    C_k: (k X Z-Y^2)^2 = f0(X,Z),
    f0 = (X^2+2Z^2)(X^2-8XZ-2Z^2).

For a primitive rational parameter k=v/u, u>0, v nonzero, write

    Delta = v^4-432u^4,       H=h(k)=log max(u,|v|).

The replacement is the same full-orbit split-first alpha=-1 gluing previously
constructed, not a pointwise choice of favorable local kernels.

The existing all-depth chart inequality is

    4(D_s-D_t) <= Delta_S/2 - 7 V_S/3 + 4 D_{s,S},         (1)

where S is a fixed finite set containing all explicit chart exceptions,

    Delta_S=sum_{p notin S} ord_p(Delta) log p,
    V_S=sum_{p notin S} ord_p(v) log p.

The source cusp length is ord_p(Delta)/6. The target keeps this length at the
unmixed quarter of the complete orbit and is smooth at the mixed three quarters.
At p|v the target has total separating length at least 7 ord_p(v)/12, while
the source is smooth. Other target nodes have a favorable sign in (1).
No upper bound on any tame contact or node depth is assumed in (1).
Its application still uses the actual proper stable-chart interpretation from
the earlier notes; the new Lean package does not construct that geometry.

The ordinary score, without the field term, is

    T(X)=W(X)-3(D(X)+delta_F(X)),

where W is the ORDINARY Arakelov self-intersection. On a common stable field,

    T(C_t)-T(C_s)
      =12(h_F(C_t)-h_F(C_s))+4(D_s-D_t)
        -4(delta_F(C_t)-delta_F(C_s)).                    (2)

The degree-64 polarized isogeny bounds the first term above by 6 log64. The
uniform genus-three lower bound for target delta is retained. No admissible
self-intersection is substituted for W.

The prior result assumed a fixed real chamber and bounded exceptional-source
cost. Those assumptions are NOT consequences of (1); removing them requires
an independent argument, supplied next for fixed elliptic parameter streams.

## 2. Fixed-place approximation on a fixed elliptic Mordell–Weil group

### Lemma (division-amplified approximation)

Let A/Q be a fixed elliptic curve, Gamma a fixed finitely generated subgroup
of A(Q), and f:A->P1 a fixed nonconstant Q-morphism. Let S be a finite set of
places of Q, and Z a finite set of algebraic points of P1 (include conjugates
as necessary). Fix local nonnegative projective proximity functions
lambda_{alpha,v}, with logarithmic poles at alpha.

For every epsilon>0 there is a constant C_epsilon such that, for P in Gamma
with f(P) outside Z,

    sum_{v in S} sum_{alpha in Z} lambda_{alpha,v}(f(P))
       <= epsilon h(f(P))+C_epsilon.                     (3)

The precise choice of local representatives changes only the constant.
One may use a maximum rather than a sum: finite root separation makes them
equivalent up to a fixed factor and bounded terms.

Thus the left side is o(h(f(P))) along any sequence in Gamma with unbounded
f-height. Constants depend on A, Gamma, f, S, Z, and epsilon. No uniformity in
varying curves, fields, targets, or a growing set of primes is asserted.

### Proof

First prove a weaker estimate with a fixed positive coefficient. A local
parameter on A and the degree-two map x:A->P1 compare proximity to a fixed
algebraic point Q0 with proximity of x(P) to x(Q0). Ramification contributes a
factor at most two; at infinity use 1/x. Roth at the real place and Ridout at
finite places give

    lambda_{Q0,v}(Q) <= C0 hhat_A(Q)+C(Q0,v),              (4)

for Q in A(Q), away from Q0. C0 can be chosen independently of Q0: the target
and its field degree affect the ineffective additive constant, not Roth's
exponent for rational approximants. Rational targets instead satisfy the
usual elementary height inequality. Targets outside the closure of Q_v are
bounded away from Q_v-points and cause no approximation issue.

Now fix m>=2. Since Gamma/m Gamma is finite, write

    P=[m]Q+R,

with Q in Gamma and R in a finite list of coset representatives. At a fixed
place, the map Q -> [m]Q+R is etale in characteristic zero, including when the
place divides m: its analytic derivative is nonzero. Its inverse branches
near any fixed target have fixed, nonzero leading derivatives. Consequently,
proximity of P to that target is bounded by the maximum of the proximities of
Q to its finitely many inverse images, plus O_m(1). There is NO factor m^2
multiplying the local proximity: etaleness preserves local vanishing order.

This maximum, not a sum over m^2 targets, is important. The inverse images are
separated in the fixed local metric. Their number and their separation may
make the constant large, but do not increase C0 with m.

Functoriality of local heights under f introduces the ramification order of
f at each preimage; it is bounded by deg f, independent of m. Applying (4)
to the finite set of inverse targets gives

    sum local proximities <= C1 hhat_A(Q)+C_m,

where C1 is independent of m (but depends on f,S,Z). On the other hand,

    hhat_A(Q)=m^{-2} hhat_A(P-R)
             <= (2/m^2) hhat_A(P)+C_m.

Finally h(f(P))=deg(f) hhat_A(P)+O(sqrt(hhat_A(P))+1), using a fixed
normalization of the canonical height. It is therefore bounded below by a
positive multiple of hhat_A(P), up to a constant. Choose m sufficiently large
so that the coefficient is below epsilon. All excluded finitely many values
are absorbed into C_epsilon. This proves (3).

The order of quantifiers matters: m is fixed AFTER epsilon and BEFORE P
varies. We are not assuming uniform Roth constants for an unbounded division
tower. This is the familiar division mechanism in the elliptic proof of
Siegel-type approximation, used here on the actual stress parameter curves.

## 3. Apply the lemma to the actual Mordell–Weil stress streams

The earlier repository constructs streams on the smooth genus-one curves

    A_c: c y^2 = 432 a^4-1,       k=1/a,                 (5)

for fixed nonzero c with a rational basepoint. Choosing that basepoint makes
A_c an elliptic curve and k a degree-two rational function. For c=11,23,26,
the archived streams supply such basepoints. The present signed row belongs
to c=-864: set a=u/v and y=A_cusp/v^2 in

    432u^4-v^4=-864 A_cusp^2.

The argument applies to any fixed finitely generated group, including a
cyclic stream or a fixed translate of its multiples. It does not claim all
parameter curves A_c have positive rank or rational points.

Take the target set to be

    Z={0,infinity} union {k:k^4=432},

and include infinity and the finite exceptional set S among the places.
The lemma implies, as H=h(k)->infinity along the stream,

    abs(log|k|)=o(H),
    abs(log|k^4-432|)=o(H),                               (6)
    sum_{p in S} (ord_p(u)+ord_p(v)) log p=o(H),
    sum_{p in S} max(0,ord_p(Delta)) log p=o(H).

For the second assertion, positive logarithmic growth is bounded by a constant
plus 4 log^+|k|. Negative growth near the four algebraic roots is bounded by
root separation and the corresponding proximity functions. Similar local
factorization gives the fixed-prime assertions, including at 2 and 3; their
fixed coefficients affect constants only.

Coprimality gives

    log u = H+o(H),      log|v| = H+o(H).

Since Delta=u^4(k^4-432),

    log|Delta|=4H+o(H).                                  (7)

Therefore Delta_S=4H+o(H) and V_S=H+o(H).

This explicitly rules out one proposed escape: on a FIXED elliptic parameter
stream, neither a fixed real cusp nor finitely many fixed primes can absorb a
positive fraction of the growing parameter height. The stream can still be
topologically dense and individual valuations can still grow without bound.
Sublinear is not the same as bounded.

## 4. The fixed-place geometric error is also sublinear

To use (1) without replacing an old hypothesis by a renamed one, one must
control the ACTUAL source stable-node contribution at S. Here is the geometric
reason it has at most logarithmic growth at the fixed bad parameters.

For a fixed one-parameter family, take a finite cover of its parameter curve
on which the family extends stably over the characteristic-zero compactified
base. Locally near a singular fibre each node has equation xy=s_j, where
s_j is a regular smoothing section, a power of the base parameter times a
unit. The normalized node-length function is a local Weil function for this
fixed boundary divisor. At a fixed arithmetic place, using an integral model
changes it by a bounded model-metric function on the compact analytic base.
A common finite cover handles the stable stack and automorphisms; normalizing
by ramification makes the resulting estimate independent of the chosen lift.

It follows that, at each fixed place p, there are finite constants C_p and
c_{p,alpha} such that

    D_s(p) <= C_p + sum_alpha c_{p,alpha}
                         lambda_{alpha,p}(k),            (8)

where alpha runs over the finitely many characteristic-zero degeneration
parameters. At p=2,3 this does NOT compute the wild stable model: the constants
and slopes may be ineffective or unknown numerically. It proves boundedness
away from the fixed degenerations and logarithmic growth near them, not a
uniform bound across arbitrary moving families.

One can formulate the same proof by extending the moduli map to the proper
stable compactification and using the boundary's model metric. This is a
standard stable-family/local-Weil-function input, not a deduction from the
scalar equation (1). Its application is to the fixed source family already
constructed, not the replacement with as-yet-unresolved individual models.

Combining (8) with (3) yields

    D_{s,S}=o(H).                                        (9)

At the complex place, the source has smooth limits at k=0 and k=infinity.
The latter is smooth hyperelliptic in the weighted double-conic model. Its
only singular moduli limits are the four cusp parameters. After stable base
change a cusp gives a genus-(1,2) separating node, with local smoothing
parameter proportional to (k^4-432)^(1/6). The separating degeneration formula
for Faltings delta gives at most a fixed multiple of logarithmic proximity.
Consequently

    delta_F(C_s) <= o(H).                                (10)

An additive constant is understood; no claim is made that delta itself tends
to zero. The uniform lower bound for genus-three target delta suffices on the
other side. There is no need to bound target proximity by this argument.

## 5. New strict-loss theorem for fixed Mordell–Weil streams

Consider any unbounded-height subsequence in a fixed stream (5), retaining
precisely the earlier full-orbit and smooth generic replacement conditions.
We do not assert that every specialization has the full orbit or prove a
Hilbert-irreducibility statement for this subgroup here.

Using (1), (7), and (9),

    4(D_s-D_t) <= (1/2)*4H-(7/3)*H+o(H)
                = -(1/3)H+o(H).                          (11)

Using (2), the fixed-degree isogeny comparison, (10), and the target delta
lower bound,

    limsup (T(C_t)-T(C_s))/h(k) <= -1/3.                 (12)

Equivalently, for every epsilon>0 there exists C_epsilon such that

    T(C_t)-T(C_s) <= (-1/3+epsilon)h(k)+C_epsilon.         (13)

Taking epsilon<1/3 in (13), a nonnegative relative gain forces bounded
parameter height. Rational bounded-height parameters are finite, and the
nonconstant map k has finite fibres. Hence there are only finitely many
full-orbit parameters in each fixed stream at which this switch can have
nonnegative relative gain. This finiteness is ineffective and is not a
statement that the source or target individually satisfies BMY.

No bounded-exceptional-cost condition or compact real chamber is needed on
these fixed Mordell–Weil streams. Primes outside S can have arbitrary depth.
The proof uses no ABC/radical estimate and no independent cycle-height bound.

If both curves are evaluated over one field, the -3d term cancels. If a target
field extends the chosen source field, its additional normalized different is
nonnegative and its -3d contribution cannot improve (13). The theorem is not
about optimizing fields separately in incomparable towers without accounting
for that optimization.

This is NOT a general arithmetic BMY inequality, NOT an effective rejection
of the present finite row, and NOT a uniform assertion when c or the parameter
curve varies. It closes the fixed-curve rational-point generator as an
asymptotic way of making this particular switch improve the source score.
The constants are ineffective because Roth–Ridout was used.

### A common height account, not separate finite/infinite optimization

The already established Kummer equality is

    4 hhat(R1)=log|u|_(6)+log|v|_(6)+(1/6)log|Delta|_(6)
                  +Lambda_{2,3,infinity}(2P).

On a fixed stream, the three displayed finite terms have leading coefficients
1,1,2/3. Thus their sum is (8/3)H+o(H). The independent section-height identity
hhat(R1)=(2/3)H+O(1) implies

    Lambda_{2,3,infinity}(2P)=o(H).                       (14)

The same conclusion follows directly from fixed-place local heights pulled
back along the fixed finite parameter cover. The remainder has NOT been set
to zero. Formula (14) is a derived restriction on a fixed global arithmetic
sequence. It says nothing about the sum over a set of primes that grows with H.

The source finite hyperelliptic-contact contribution at p>=5 is H+o(H), the
source separating contribution is (2/3)H+o(H), and the source-good k=0 contribution
to the elliptic height is H+o(H). These are different geometric quantities;
the Kummer height combines them rather than identifying them.

### Why the real-cusp escape was tempting

Let L=-log|k^4-432| near a real cusp. The source separating delta has leading
term (4/9)L. In the full-orbit target only the unmixed quarter has the same
node, so its average leading term is (1/9)L; the mixed fibres are smooth.
The possible metric gain is consequently (4/3)L.
The previously identified boundary term in this region is

    -(1/3)H-(1/2)L+O(1).

Their combined gate is

    -(1/3)H+(5/6)L+O(1),                                (15)

before other costs. A necessary leading-scale escape through this gate would
require L/H>2/5. It is NOT a sufficient condition for an improved score. The
new lemma gives L/H->0 on every fixed Mordell–Weil stream, so that escape is
unavailable to this generator. General rational approximations to the cusp
need not satisfy this restriction; using them changes the generator and can
change its square class and global field costs.

## 6. An independent finite test of the source regulator coefficient

The algebraic cycle point Q_e and its exact specialization comparison remain
unproved in the current Lean package. We do not fill that gap by defining Q_e
to be an explicitly summable finite divisor. Nevertheless, the finite divisor
can test any proposed normalization and can reveal a missing descent sign.

Let the finite specialization satisfy p=3 mod4, source/Prym smoothness,
k^2=w(z), kappa^2=eta, and let the displayed B_{z,k} have ordinary irreducible
Frobenius polynomial

    P_B(T)=T^4+b T^2+p^2.

Set d>0 by 8p-4b=2d^2. If F_B,V_B are its Frobenius and Verschiebung, then

    2(F_B+V_B)=epsilon*d*e_B,       epsilon=+1 or -1.     (16)

The possible sign is determined by the Cartier action once the endomorphism
identity up to sign is established by the ordinary irreducible Frobenius-field
argument. The program checks irreducibility, ordinarity, and the Cartier/RM
matrix comparison; a differential comparison alone is not offered as a proof
of equality of arbitrary positive-characteristic endomorphisms.

There is one further sign. Put

    chi_t = Legendre_p(16(z-4)^2/(z^2+16)).

The ordered allowable-Prym comparison changes sign under t->-t. Thus the
actual source Prym and the displayed B_z differ by chi_t in Frobenius. This
quadratic character cancels in several zero/nonzero arguments, but NOT in a
signed coefficient test. The earlier parameter example p=43,z=2 has chi_t=-1.

Let T=(4,-10) on E:y^2=x^3+9x, N_C=#C(Fp), and

    S_p=sum_{P in C(Fp)} pi(P) in E(Fp),

using the actual source quotient including its points at infinity. At these
zero-trace specializations N_C=p+1. The Poincare/Frobenius comparison, if
realized for the actual extracted cycle with dyadic coefficients, predicts

    [d] Q_e = chi_t * epsilon * ( [2 N_C]T - [4]S_p ).    (17)

To see the coefficients, the source endomorphism f_B^dagger e_B f_B is
(4 chi_t epsilon/d)(F+V), since F+V vanishes on the elliptic quotient. Its
canonical pullback is ((p+1)e0 - sum rational points), and
pi_*e0=(O+T)/2. These yield (17). All these line/cycle identities must still
be constructed at the indicated coefficient level; the new finite code does
not supply them.

### Computation

`check_frobenius.py` computes 38 ordinary irreducible specializations over
13 primes: 11,19,23,31,43,47,59,67,71,79,83,103,107. It counts B over Fp and
Fp^2, forms the Frobenius polynomial, computes the Cartier matrix and RM sign,
counts the source by its quotient, sums its actual quotient points, evaluates
the section, and includes chi_t. Four source censuses are repeated by direct
plane-equation enumeration, independently of quotient-fibre counting.

In EVERY row, the exact finite points satisfy

    chi_t epsilon(2N_C T-4S_p) = [2d] P,                 (18)

where P is the untwisted R1 with the chosen kappa. For example:

    p=43,z=2,k=21,kappa=13: chi_t=-1, epsilon=1, d=2,
      raw signed shadow=(17,32), corrected=(17,11)=[4]P.

    p=43,z=5,k=10,kappa=19: chi_t=1, epsilon=-1, d=4,
      corrected=(1,15)=[8]P.

    p=67,z=1,k=31,kappa=23: chi_t=1, epsilon=1, d=2,
      corrected=(26,16)=[4]P.

    p=107,z=9,k=16,kappa=45: chi_t=-1, epsilon=-1, d=16,
      corrected=(35,60)=[32]P.

If the actual geometric identity Q_e=cR1 and a dyadic coefficient c are
proved, (18) imposes c=2 modulo the odd parts of the section orders after
removing gcd with d. The lcm of those moduli is

    176715 = 3^3*5*7*11*17.

This is a conditional coefficient diagnostic, not a proof that c=2. An
unbounded rational number with a power-of-two denominator is not determined
by finitely many such congruences. More primes alone do not solve the missing
geometric problem. No claim is made that a finite torsion class remains
nonzero after tensoring with Q.

## 7. Verification and non-circular dependency map

Mechanism theorem (3) uses: finite generation of the fixed parameter group,
Roth and Ridout with their original coefficient-independent approximation
exponent, the etaleness of [m], and quadratic canonical-height scaling. It
uses neither an Arakelov target nor a claim about Q_e.

Stress result (13) uses: (3), the already constructed all-depth stable charts
and complete orbit weights, standard logarithmic local growth of a fixed
stable family, separating delta asymptotics, the uniform target delta lower
bound, and the fixed-degree isogeny comparison. It does not posit the desired
score bound as an input. It remains paper-level geometry, not a new Lean proof.

Finite check (18) uses: the actual finite equations, field arithmetic, point
counts, divisor summation, and explicitly retained signs. The relation of its
left side to Q_e is still a geometric comparison, not a definition.

`check_frobenius.py` performs 467 exact assertions for the 38 rows and four
independent direct censuses. These are not 467 distinct research theorems.
`check_coefficients.py` verifies only the coefficient arithmetic in the
asymptotic applications; it is not a computational proof of Roth or stability.

Remaining substantive gaps:
* exact source Ceresa/Poincare comparison and the coefficient c;
* the target's actual cycle and its complementary regulator component;
* effective constants and the remaining fixed-prime/analytic bounds for the
  individual stress example;
* alternatives changing the parameter curve, c, or the moduli image, rather
  than retrying the fixed-Mordell-Weil generator now covered by (13).

No new global stress row is admitted, and no general contact-control theorem
is claimed. No actual field ramification is counted twice.
