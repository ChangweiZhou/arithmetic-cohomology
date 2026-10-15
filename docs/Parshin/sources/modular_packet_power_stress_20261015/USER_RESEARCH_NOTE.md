# Double squeeze: a level-three Galois realization, missing inertia costs, and power-constrained cusp approximants

## 0. Scope and provenance

Reviewed live repository: `ChangweiZhou/arithmetic-cohomology`,
`codex/parshin-branch@7db316c7cdbd2b68e56a2cb4bb3c80284d7606ab`.
The new `INTRINSIC_DESCENT_20261015.txt` receipt records the previous A4,
field-of-moduli, scalar-inertia and intrinsic discriminant consequences. It
retains actual stable models, HSS comparisons, local different identifications
and effective Arakelov remainders as geometric/arithmetic inputs. No new Lean
build or repository mutation was performed in this iteration.

This note has three new outputs, of different kinds:

1. An exact modular identification: after a fixed constant extension, the
   coefficient cover is the projective 3-torsion cover of an explicit elliptic
   curve. This is not an asserted isogeny to the genus-three Jacobians.
2. A stronger intrinsic field-cost lower bound. Some order-two inertia is
   invisible to the norm of the reconstruction character. Actual stable
   components and the involutions of a smooth plane quartic detect it.
3. Actual global square- and fourth-power cusp approximants. They remove the
   entire new denominator-parity cost, without choosing different kernels at
   different primes. Small tested examples still have negative costed main
   expressions; larger examples have incomplete arithmetic accounts.

No squarefree-value hypothesis, ABC statement, desired BMY inequality, Ceresa
identity or choice of the coefficient c is used. No complete BMY score, full
new field discriminant, effective finite rejection or counterexample is claimed.

Notation below distinguishes a paper-level geometric implication from a
polynomial calculation. The checkers certify the stated exact algebra and
finite arithmetic, not proper stable schemes or l-adic representations in Lean.

## 1. The same source, target, and previous intrinsic bound

The source is

    C_k: (k X Z-Y^2)^2=(X^2+2Z^2)(X^2-8XZ-2Z^2).

For k=v/u with coprime positive integers u,v, set

    Delta=v^4-432u^4, H=h(k), ell=-log|k^4-432|.

The target is the existing globally labelled alpha=-1 HSS split-first target.
The full-orbit coefficient field is L0=Q(q,i), of degree 24 over Q. Write

    N(q)=4(q-2)(q+1)(q^2+2q+10)(5q^2-2q+2),
    D(q)=(q^2+2)(q^2+8q-2)
          *(q^4-4q^3+8q^2+8q+4)
          *(17q^4+20q^3-24q^2-40q+68),
    N(q)^2=k^2 D(q),
    z=-16(q-2)^2(q+1)^2/((q^2+2)(q^2+8q-2)),
    z^3+k^2 z^2+144z+16k^2=0.

The previous paper-level geometric result, formalized with its realization
inputs explicit, gives M_{Q(i)}(target)=L0 for the nine original samples and
generically outside a finite exceptional set. Consequently any stable field F
of definition of a form of the geometric target satisfies L0 contained in F(i).
The new finite samples below carry their own reduction-type certificates for
this containment; they do not rely on an uncomputed exceptional set.

Let B=Bhom(v,u)=u^18 Bcal(v^2/u^2), where

    Bcal(w)=B2(w) B3(w) B4(w),
    B2=13783175w^2-79509600w-4368681216,
    B3=1649w^3+73024w^2-5136048w+60466176,
    B4=5035825w^4-314015840w^3+7264941568w^2
         -73569669120w+279595597824.

Retain

    C3(Delta)=sum_{p>=5, p|Delta, 3 does not divide ord_p Delta} log p,
    O2unit(B)=sum_{p>=5, p does not divide uvDelta,
                       ord_p B odd} log p.

The preceding intrinsic lower bound was

    d_F >= (2/3)C3 + O2unit/24,
    d_F=log|Disc(F)|/[F:Q].

The existing two-sided cusp comparison, under its fixed-family and bounded
exceptional-neighborhood realizations, is

    T_target-T_source = -H/3+5ell/6+O(1),
    T_target = H-5ell/18+O(1),
    T(X)=ordinary omega_bar^2(X)-3(D(X)+delta_F(X)).

The retained-field score is S_F=T_target-3d_F. We use ordinary, not admissible,
Arakelov self-intersection throughout.

## 2. The actual coefficient cover is a projective mod-3 torsion cover

Put a=12sqrt(3), b=3sqrt(3)-5, and C=Q(i,sqrt(3)). Define

    theta(q)=(bq-2)/(q+b).

For the Hesse pencil x^3+y^3+z^3-3theta xyz=0, the j-function is

    j_H(theta)=27 theta^3(theta^3+8)^3/(theta^3-1)^3.

A direct identity in C(q) is

    j_H(theta(q)) = 1728(a-w(q))/(a+w(q)),   w(q)=N(q)^2/D(q).       (M1)

The fractional-linear theta transformation has nonzero determinant. An
explicit elliptic curve with this latter j-invariant is

    E_aux,k: y^2=x^3-6(k^2-a)x-8k(k^2-a),
    Disc(E_aux,k)=-13824(k^2-a)^2(k^2+a),
    j(E_aux,k)=1728(a-k^2)/(a+k^2).                               (M2)

The checker proves (M1), both identities (M2), the Hesse Weierstrass j-formula,
and the nine constant Hesse flexes and their Hessian equations. It also computes
SL2(F3) and its twelve even projective permutations explicitly.

### Moduli interpretation and field statement

The classical Hesse theorem identifies its parameter line with X(3), with the
nine flexes providing level-three torsion after a flex is selected as origin.
This theorem, not a count of twelve matrices alone, supplies the modular meaning.
The connected degree-twelve pullback along (M2) is exactly C(k,q)/C(k): (M1)
identifies its coordinate, and the existing cover supplies connectedness and
degree. The smooth projective pullback has genus five.

An elliptic curve with the same generic j is a quadratic twist of the Hesse
curve. Quadratic twisting acts centrally on E[3] and disappears after
projectivization. Hence

    C(k,q) is the fixed field of ker(P rho_{E_aux,k,3}),
    image(P rho_{E_aux,k,3}) = PSL2(F3) = A4.                     (M3)

At a full-degree rational specialization, the corresponding assertion is for
C(q)/C. Indeed L0 intersect C=Q(i): otherwise the A4 extension would have a
quadratic quotient. Thus the fixed constant extension does not shrink its
degree twelve. Restrict to the ordinary generic locus, excluding the finitely
many special j or singular parameters when necessary.

This identifies an ACTUAL two-dimensional mod-3 representation behind the
coefficient field. It does not identify E_aux with the RM elliptic regulator
curve Y^2=X^3+81(z^2-48)^2X, does not assert an isogeny to J(C_k), and does not
invoke a modularity-lifting theorem. The constant extension C is used to
express the modular identification, not silently added to a stress field at
zero cost. It is ramified only at fixed primes.

## 3. A nonhyperelliptic genus-three curve cannot absorb every involution

The previous intrinsic argument excluded a curve automorphism acting as -I on
H^1. There is a second forbidden order-two spectrum that matters here.

**Lemma.** Every nonidentity involution of a smooth nonhyperelliptic genus-three
curve in characteristic zero has H^1 eigenvalue multiplicities (+1)^2(-1)^4.
In particular (+1)^4(-1)^2 and (-1)^6 cannot occur.

Proof. Use the canonical smooth plane quartic. Projectively an involution has
one fixed line and one isolated fixed point, so choose its action as
[X:Y:Z] -> [-X:Y:Z]. Its quartic equation must be even in X: an odd equation
would be divisible by X and reducible. The isolated point cannot lie on the
quartic, since the absence of the X^4 coefficient would make it singular.
The fixed line intersects in four distinct points; a repeated intersection
would again be a singular point because the X derivative vanishes on the line.
Thus there are four fixed points. Riemann-Hurwitz gives quotient genus one.
Invariant cohomology has dimension two and anti-invariant cohomology dimension
four. This proves the lemma.

**Local consequence.** Suppose a potentially good Jacobian of a smooth
nonhyperelliptic genus-three curve has a tame inertia involution with spectrum
(+1)^4(-1)^2 or (-1)^6. No form of the same geometric curve is semistable over an
extension of odd ramification index.

Indeed potential good reduction makes the inertial image finite. Semistability
makes it unipotent, so it would have to be trivial. In a different form the
inertial action is multiplied by a curve-automorphism cocycle. Cancelling the
specified involution would require an automorphism with that same forbidden
spectrum. Faithfulness of the Jacobian/Tate action identifies its square with
the identity; the preceding lemma then applies. An odd-ramification extension
preserves the order-two tame inertia quotient.

This is a geometric restriction on forms of this same curve, not a restriction
on replacing it by a different isogenous curve. It uses the standard
semistable/unipotent criterion and faithful canonical/Tate action. No final
height inequality appears in its premises.

## 4. Apply the stronger obstruction to the existing stable charts

Let S contain the fixed exceptions of the actual previously constructed cusp
and denominator charts. For the executed arithmetic lower bounds we retain the
conservative preceding chart set

    S={2,3,5,7,13,17,23,97,457}.

Only the inherited tame-chart range is claimed; the extra terms are not assigned
at excluded primes. A larger verified exceptional set can always be used, with
those finitely many terms omitted. This is not a newly calculated complete
spreading-out model or a full exceptional-place modulus for an effective score.

### 4.1 Unmixed cusps reveal a missing cost at odd orders divisible by three

Let p outside S divide Delta, and N=ord_p Delta. The coefficient-field index is

    e3=3/gcd(3,N).

This is exact in the tame chart. Shift the cubic by z=X-k^2/3. The Newton slope
is -N/3. If N is divisible by three, scaling X gives a separable unit cubic in
the residue field and requires only an unramified extension. Otherwise adjoining
a cube root of a uniformizer suffices, and the valuation forces index three.
The quartic over the cubic is unramified at this cusp: its discriminant is

    Disc_x R_z = -2^14*3^6*z^2*(z^2+144)^2,

a unit in the retained chart. Leading-coordinate exceptions are included in S.

The unmixed quarter of the complete orbit has the existing node parameter
s with s^2 equal to a unit times epsilon, where epsilon is the cubic collision
coordinate. Over L0 its integer order is N/gcd(3,N), whose parity is N mod 2.
The stable chart has a genus-two main component and one elliptic tail. Under
s -> -s the main component is fixed; the tail coordinate x coming from s^3 x
changes sign. Its H^1 action is (+1)^4(-1)^2.

The actual curve-involution twist does not change this conclusion. The checker
uses the archived rational HSS functions and proves along r(q)=q^2+2q-2=0:

    ord_r(lambda_B/v)=2, ord_r(sigma)=-4,
    ord_r(z^2-48)=1, ord_r(k^4-432)=3.

At a cusp v is a unit; the involution twist has even order, so it is removed by
coordinate scaling and at most an unramified unit extension. The geometric
inertia just described is therefore the relevant one for the actual curve.

For N odd, the forbidden-spectrum lemma forces an additional even relative
ramification index at the unmixed quarter. Normalize the different in a stable
field F, using L0 contained in F(i). Since the total residue-degree mass of the
unmixed places of L0 is [L0:Q]/(4e3), this extra stage contributes at least

    (1/(8e3))*log p.

Together with the coefficient-field mass 1-1/e3, the mandatory lower coefficient is

    N modulo 6:     0       1       2       3       4       5
    coefficient:    0     17/24    2/3     1/8     2/3    17/24.    (I1)

This is a LOWER bound, not an exact minimal discriminant. We do not force the
same extra cost at the mixed three quarters: there an allowed bielliptic
involution can occur, so the present argument deliberately does not price it.

In particular N=3 is not free. The old mod-three cusp term vanishes there;
the new unmixed involution contributes (1/8)log p.

### 4.2 Denominator oddness has a determinant-invisible cost

If p outside S divides v with n=ord_p v, the source is good and the coefficient
cover is unramified. The q=2 label has normalized weight 1/6. Its stable model
has a rational central component and three elliptic tails. The three tails
all change sign under s -> -s, where s^2=m=q-2. Thus the H^1 action is -I_6.

The checker reconfirms the actual expansions

    lambda_B/v=-216i*m^3+O(m^4), sigma=128m^3+O(m^4).

Since ord_p v=ord_p m=n, the curve-involution twist has order -4n, which is even.
If n is odd, the scalar obstruction therefore forces even stable ramification
at this one-sixth of the coefficient places. Its normalized cost is at least

    (1/12)log p.                                             (I2)

There is a useful representation-theoretic explanation of why the norm missed
this. At such a tame denominator fibre, the induced twelve-dimensional packet
Ind_{G_L0}^{G_Q(i)} chi_sigma has two negative and ten positive inertia
characters. Its determinant is +1, but its tame conductor is two. Replacing a
representation by its determinant can erase this entire cost. The intrinsic
bound (I2) uses the curve-inertia argument, not an unjustified identification of
an arbitrary Artin conductor with a field discriminant.

## 5. New combined intrinsic lower bound and necessary gate

Define the two additional quantities, only outside S:

    Aodd(Delta)=sum_{p outside S, ord_p Delta odd}
                       gcd(3,ord_p Delta)*log p,
    Vodd(v)=sum_{p outside S, ord_p v odd} log p.

For a full-moduli target and ANY stable field F of ANY form of that geometric
curve, the new bound is

    d_F >= (2/3)C3 + Aodd/24 + Vodd/12 + O2unit/24.            (I3)

At a cusp, the two terms are different stages of the same tower: coefficient
ramification and further stable ramification. Denominator and unit-contact
supports are disjoint from the cusp support and from one another. There is no
duplicate reconstruction-different charge. Adjoining i is unramified at odd
primes, so normalized odd contributions transfer back from F(i) to F.

Using the independently derived target score gives

    S_F <= H-5ell/18 -2C3-Aodd/8-Vodd/4-O2unit/8+O(1).        (I4)

This is not a bound on deep contact itself: arbitrary even orders can still
avoid the new order-two contributions. It is a more informative necessary
condition on a whole global specialization.

## 6. Back: remove the new denominator cost globally

There is a direct construction that defeats the denominator-parity term,
without selecting independent local parameters. Fix m=2 or m=4 and put

    k=(s/t)^m, gcd(s,t)=1, s,t>0,
    u=t^m, v=s^m.

Then Vodd(v)=0 at EVERY prime, exactly. Approximate

    beta_m=432^(1/(4m))

by congruence-adjusted continued-fraction convergents s/t. Consecutive
convergents form a unimodular matrix, so bounded integer combinations can
satisfy any fixed primitive residue prescription. The same argument established
in the previous cusp-escape note gives

    |s/t-beta_m| <= C_M/t^2,
    ell >= (2/m)H-C_M.                                     (P1)

The modulus is fixed before the sequence varies. To obtain the bounded
exceptional-place errors in the geometric score comparison, choose a fixed
rational s0/t0 satisfying the desired orbit conditions and whose m-th power
avoids all degeneration parameters, and impose sufficiently small fixed
neighborhoods of s0/t0 at the finitely many exceptional places. This is possible
on the r=s/t line; we do not require an arbitrary unrelated k0 to be an m-th
power at every prime.

The full orbit can still be enforced. Taking s/t=1 modulo 5 and 19 gives k=1
there. The source cubic is irreducible modulo 5 at k=1. At 19 it has the simple
root z=15, and the corresponding Prym quartic is irreducible. The checker
verifies these actual polynomials. A real q-embedding excludes i from Q(q),
so the coefficient degree is 24. Thus forcing v to be an even power does not
collapse the full orbit.

### The tradeoff is explicit

The inherited two-sided relative score and (P1) imply

    T_t-T_s >= ((5-m)/(3m))H-O(1),
    T_t <= (1-5/(9m))H+O(1).

For the optional sharp limits, classical Roth gives ell/H -> 2/m. It is not
needed for either displayed one-sided inequality. The comparison is

    m   ell/H   relative-gain slope   target budget   allowed d_F/H
    1     2            4/3               4/9             4/27
    2     1            1/2              13/18            13/54
    4    1/2          1/12              31/36            31/108.

Powers two and four retain positive relative gain while removing Vodd.
They also increase the cusp-value size:

    log|Delta|=(4-2/m)H+o(H),

namely 3H for m=2 and 7H/2 for m=4, compared with 2H for the original exponent-two
k-approximants. Thus small cube-sensitive support is harder, not automatically
easier. No success is inferred just from removing one cost term.

Under bounded fixed-place orders and disjointness, log|Bhom|=18H+O(1).
Let A2(B)=sum floor(ord_p B/2)log p outside the fixed exceptional set.
From (I4), a necessary condition for nonnegative absolute stress is

    A2(B) >= (5+20/(9m))H +8C3 +Aodd/2 +Vodd -O(1).        (P2)

If all cusp terms were sublinear, the necessary logarithmic even-part fraction
would be 55/81 for m=2 and 50/81 for m=4, rather than 65/81 for m=1. These are
necessary conditions only, and the larger Delta may counteract their apparent
improvement. No upper bound for square parts has been assumed.

## 7. Execute the new generators, including a pure-cube control

### 7.1 Thirteen larger parameters

The checker constructs six m=2 parameters and six m=4 parameters with a fixed
modulus 95*31^2. Besides the full-orbit residues, it sets

    k = -(53277/11686) modulo 31^2.

The chosen residue is both a square and a fourth power modulo 31^2. Since the
raw target moduli depend on q and k^2, the previously used q=8 contact control
at 31 persists. The companion finite-field checker independently reruns the
one-hyperelliptic/eleven-nonhyperelliptic test at this 31-control, and the
parameter checker verifies the residue and the order-one Bhom valuation for
every new row. Thus these are actual full-moduli targets, not an assumed
field-of-definition condition.

A thirteenth m=4 row also imposes

    ord_229(Delta)=3, Bhom not divisible by 229,

by lifting r^(16)=432 modulo 229^4 and then shifting the root by 229^3.
Its denominator remains a global fourth power. The old C3 cost at 229 is zero,
but the new term gives exactly the lower contribution (1/8)log229. This is an
actual simultaneous congruence construction, not a local arc unrelated to the
rational parameter.

All thirteen rows have exact isolation certificates for beta_m, verified
continued-fraction digits, primitive coordinates, approximation bounds and
Vodd=0. Eleven have a positive relative MAIN expression. A certified prime
sieve up to 50000 gives only partial discriminant lower bounds; the resulting
costed upper-main expressions remain nonnegative. These are UNRESOLVED rows,
not admissions. Large unknown cofactors are not declared prime, squarefree,
cheap, or harmless. No full Arakelov error is evaluated.

### 7.2 Three smaller square-parameter tests

To obtain more decisive arithmetic controls, three smaller m=2 parameters are
constructed with modulus 95. They have genuine positive relative main
expressions. Exact partial factorizations, with every used prime proved by
trial division, yield negative costed target main expressions:

    index   H           relative main   intrinsic d lower   costed target main
      7     28.284487      0.415016          10.267130           -5.797962
      9     29.561250      1.155314          23.377331          -44.240432
     10     34.411382      4.745240          12.172769           -7.512158.

These are NEW parameters, not the old nine rows. Their moduli certificates
are independently checked on the actual HSS coefficients at all twelve deck
images:

    index 7:  p=281, q=113;
    index 9:  p=137, q=27;
    index10:  p=281, q=113.

At the chosen image the model is smooth hyperelliptic after stabilization;
the other eleven are smooth plane quartics. The used contact prime has full
Bhom valuation one and does not divide uvDelta. At infinity the binary-form
checks are included by the retained exact evaluator.

All large unproved cofactors are omitted. For certified products

    C=product of cusp primes with exponent not divisible by three,
    A=product p^gcd(3,ord_p Delta) over the used odd cusp orders outside S,
    O=product of used unit-contact primes,

the exact sign certificate is

    v^72 |Delta|^20 < u^80 C^144 A^9 O^9.                  (P3)

It implies negativity of H-5ell/18-3[(2/3)log C+(log A)/24+(log O)/24].
Decimal logarithms in the table are diagnostics, not sign proofs.

The larger modulus needed for all bounded geometric exceptional-place errors
has not been evaluated in these finite tests. No table entry is a complete
finite BMY score or a proved finite rejection after its O(1) error. The test
shows that denominator parity really was removed, while cusp and contact
costs can still consume the available main expression.

## 8. What the two directions have gained

The front now retains more than the determinant of a character packet. The
new trace obstruction explains why some residual inertia cannot be absorbed
by changing the form of a plane quartic, even when a cubic conductor test or
quadratic norm sees no obstruction. The A4 coefficient representation itself
has the explicit level-three elliptic realization (M1)-(M3).

The back has a genuinely changed global generator, with an exact vanishing
of Vodd, a quantified approximation tradeoff, and checked full-moduli samples.
It does not merely ask a larger version of the old cusp sampler to get lucky.

The next discriminating task is simultaneous control of C3, Aodd and the
square part of Bhom on this new generator, or a different geometric target.
A level-three interpretation alone does not prove a bound for those polynomial
values, and level lowering cannot be invoked as a substitute for that bound.
The exact Ceresa/Poincare identification and coefficient c remain unresolved
at their previous geometric boundary; no step above assumes them.

## 9. Verification and references

Run `python -B run_checks.py`. Python 3 with SymPy suffices; no network, Sage,
PARI, Lean, primality oracle or full-factorization service is used by the checks.
The retained partial factorizations are inputs, but their products, all used
prime proofs and all full-integer valuations are verified afresh. Unused
cofactors receive no primality assertion.

The source-dependent evaluators under inputs/ are copied from the supplied
previous packages with their hashes in PROVENANCE.json. The modular and
inertia scripts use exact rational/algebraic fields; the finite evaluator uses
exact Gaussian residue fields and first jets. The numerical logarithms do not
supply any theorem or admission. Repeated finite controls are not counted as
new research theorems.

Primary external inputs:

* M. Artebani and I. Dolgachev, The Hesse pencil of plane cubic curves,
  arXiv:math/0611590, Section 2: Hesse level-three structure and X(3).
  https://arxiv.org/html/math/0611590
* The Stacks Project, Riemann-Hurwitz, tag 0C1B.
  https://stacks.math.columbia.edu/tag/0C1B
* A. Silverberg and Yu. G. Zarhin, Etale cohomology and reduction of abelian
  varieties, arXiv:math/9808125: semistable/unipotent criterion.
  https://arxiv.org/abs/math/9808125
* J. S. Milne, Algebraic Number Theory, different exponents and discriminant
  towers. https://www.jmilne.org/math/CourseNotes/ANT.pdf
* J. Hanselman, S. Schiavone and J. Sijsling, Gluing curves of genus 1 and 2
  along their 2-torsion, arXiv:2005.03587: the retained polarized gluing and
  central-twist realization. https://arxiv.org/html/2005.03587v2

Project geometric inputs: the previous actual unmixed-cusp, tricuspidal,
full-orbit and contact charts; the intrinsic field-of-moduli theorem;
fixed-family boundary/Hodge/delta comparison; and ordinary Noether with the
same normalization. These are not replaced by new names for the desired
bound. No new full stable model, finite error enclosure or general BMY result
is claimed.
