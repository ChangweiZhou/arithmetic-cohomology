# Double squeeze: a complete horizontal divisor account and a positive relative-stress escape

## 0. Scope

Reviewed repository: ChangweiZhou/arithmetic-cohomology, codex/parshin-branch,
9a3effc60f243efa1a47a462a2fcf0d0b467c890, 14 October 2026.
The new receipt proves the finite-generation/division algebra and the fixed-stream
loss conditional on Roth/Ridout and geometric/analytic realizations. It also
checks the twist-aware finite Frobenius identities, but explicitly does not
identify the actual Ceresa specialization or prove c=2. We have not rerun Lean.

This iteration does NOT assign c from more finite congruences. It changes the
back-side generator and proves the geometric completeness needed to distinguish
an upper bound from an actual relative gain.

New outputs:
1. On the actual genus-five q/k parameter cover, known nodal fibres and nine
   explicitly checked smooth-hyperelliptic fibres exhaust the entire genus-three
   Petri/Hodge degree. This determines the whole characteristic-zero boundary.
2. An exact field norm of the resulting divisor-ratio function gives a small
   global polynomial account, reproducing the known arithmetic contact primes.
3. Rational cusp approximants, constrained to fixed local congruence classes and
   with full q-orbit certified by reductions at 5 and 19, have eventually positive
   ordinary source-to-target score gain of at least (4/3)h(k)-O(1). With Roth, the
   normalized relative gain tends to 4/3.

This is NOT a claim of a positive absolute BMY deficit. In particular the
source and target are compared over the SAME stable field. A separately priced
replacement field relative to the old source field may consume the relative
gain. No complete numerical stress row, new maximal-order discriminant or
Ceresa-height normalization is supplied.

The new geometric results are paper-level arguments using the actual earlier
stable charts, polarized isogeny and standard stable-reduction/Petri facts.
Exact algebraic computations do not by themselves construct proper schemes.

## 1. Actual parameter cover and known source geometry

Use the previous polynomials

    N(q)=4(q-2)(q+1)(q^2+2q+10)(5q^2-2q+2),
    D(q)=(q^2+2)(q^2+8q-2)
         (q^4-4q^3+8q^2+8q+4)
         (17q^4+20q^3-24q^2-40q+68).

Let B be the smooth projective curve

    y_B^2=D(q),  k=N(q)/y_B.

D is squarefree of degree twelve. B has genus five, q:B->P1 has degree two,
and k:B->P1 has degree twelve. The latter follows either from the field
extension or its pole divisor: the twelve simple zeros of D give twelve
simple poles of k. Work over Q(i) for the actual labelled gluing.

Put

    p(q)=q^2-10q-2,
    r(q)=q^2+2q-2,
    h(q)=13q^4-8q^3+24q^2+16q+52,
    A(q)=5q^2-2q+2.

The exact identity

    N(q)^4-432D(q)^2=16(p(q)r(q)h(q))^3

locates all cusp fibres. The eight q-roots give sixteen points of B, with
order three for k^4-432. The source

    C_s: (kXZ-Y^2)^2=(X^2+2Z^2)(X^2-8XZ-2Z^2)

has smooth ordinary plane-quartic fibres at every finite k except k^4=432.
This also follows from the discriminant of its Y=0 binary quartic; the other
possible singularity equations reduce to the squarefreeness of f0.
Each cusp stabilizes to a genus-(2,1) separating node of length ord(k^4-432)/6.
At k=infinity the weighted model is smooth hyperelliptic with contact ord(1/k).
These are the explicit source models used in the existing programme.

All degrees below are normalized stable degrees: pull everything to one fixed
finite cover of B carrying the required stable families and isogeny, compute
degrees there and divide by its degree over B. This definition retains
fractional boundary multiplicities; it is not a statement about an unstabilized
singular plane model.

On B, therefore,

    deg H_s=12,  deg D0_s=0,  deg D1_s=8.

The ordinary genus-three Petri divisor relation is

    [H]+[D0]+3[D1]=9 lambda.

It gives deg lambda_s=4. This is the known Cartier-divisor identity, NOT BMY.

## 2. Nine actual simple hyperelliptic fibres of the target

Keep the same globally labelled alpha=-1 HSS replacement, not a new local
kernel choice. Define

    V2(q)=7q^2+8q-8,
    V3(q)=q^3+8q^2+10q+12,
    V4(q)=q^4+2q^2-4q+2,
    V(q)=V2(q)V3(q)V4(q).

V is squarefree of degree nine and is coprime to N D p r h. Thus every one of
its nine geometric roots has two unramified lifts to B, with nonzero finite k
away from the source cusp locus.

The checker DOES NOT simply assert that zeros of the reconstruction scalar
are smooth hyperelliptic reductions. It reduces the actual HSS coefficients
and their first q derivatives in Q(i)[q]/(Vj), for j=2,3,4.
Write the raw quartic

    F=a X^4+H2(Y,Z)X^2+H4(Y,Z),
    Q=2aX^2+H2, G=H2^2-4aH4.

At every root of V it verifies:
* a is nonzero;
* G vanishes identically;
* Q defines a nonsingular conic;
* the first derivative of G gives a squarefree binary quartic;
* that branch divisor is disjoint from the projection ramification of Q;
* any branch root at infinity is simple and the conic projection is unramified
  there (the V3 calculation has such an infinity root);
* the actual reconstruction scalar has a simple zero.

These are unit statements in the entire quotient algebra: they certify every
geometric root, not selected numerical examples. The rational parameter and
leading-scalar denominators are nonzero at these points. The actual curve
involution twist is therefore a local unit and is removable geometrically by
an unramified change; it does not change the stable type.

For a local parameter m=q-q0, after s^2=m the standard weighted model is

    Q=sU, U^2=G/m

up to units. It is smooth, with special fibre the double cover of the conic
branched at eight distinct points. Adjunction gives its canonical O(1), and
the Petri multiplication has residual coefficient s times a unit. Each point
of B thus contributes normalized hyperelliptic contact 1/2 and no nodes.
There are eighteen such points, giving

    deg H_t >= 18*(1/2)=9.

The checker supplies equations and separability/disjointness certificates;
the weighted-complete-intersection interpretation is the geometric argument.

## 3. Global positivity closes the missing horizontal boundary

The previously constructed target charts give the following lower degrees on B:

    source-cusp unmixed points: 4 points * length 1/2 = 2;
    q=2: 2 points * 3 nodes * length 1/2 = 3;
    A(q)=0: 4 points * 1 node * length 1 = 4.

Thus deg D1_t >= 9. This uses actual node parameters from the existing charts,
not an inference from decomposability of the Jacobian alone. The mixed source
cusp points are smooth.

After a common characteristic-zero stable cover the source Jacobian is an
abelian scheme (all its stable reductions are compact type). The actual
isogeny and its dual extend; their composites are multiplication by a fixed
power of two. Two is invertible on this characteristic-zero base. Consequently
the induced maps on invariant differentials are inverse up to a unit, and

    deg lambda_t=deg lambda_s=4.

This statement is about normalized geometric degrees. It does not claim that
integral Hodge lattices at the arithmetic primes 2 and 3 are identical.

Now use effectiveness of H_t, D0_t, D1_t and the Petri relation:

    36=9 deg lambda_t=deg H_t+deg D0_t+3 deg D1_t >= 9+0+27=36.

Equality is forced. An effective leftover divisor of degree zero on a proper
curve is zero. Hence

    deg H_t=9, D0_t=0, deg D1_t=9,

and there are NO OTHER characteristic-zero contact or nodal fibres beyond
those already counted. In particular all known lower multiplicities are exact.

This is the logical point that was missing from the old upper-bound stress
gate. It permits a LOWER as well as an upper comparison. No inequality being
tested appears among its premises.

Let f:B->P1_k. Divisor pushforward gives the exact averaged nodal divisor

    (1/12) f_* D1_t = (1/24) div_0(k^4-432)+(7/12)[0],
    (1/12) f_* D1_s = (1/6) div_0(k^4-432).

These are divisors, not just degree equalities. The full q orbit is needed
when applying their averaged arithmetic values to one labelled replacement.

## 4. A concrete global norm for the same divisor account

The unmixed source-cusp q points are r(q)=0 in the existing labels. Equivalently,
the limiting marked endpoint collides with the two rational branch points;
its raw coefficients have the unmixed pole profile. Combining the divisors
above gives, on B,

    2(H_t-H_s+3D1_t-3D1_s) = div F(q),

where

    F(q)=V(q)*(q-2)^9*A(q)^6 / (D(q)*p(q)^3*h(q)^3).

Numerator and denominator have degree thirty, so there is no omitted infinity
term in this q-coordinate identity. The raw reconstruction square class is
not being substituted for a canonical Petri divisor.

For w=k^2, define

    B2(w)=13783175w^2-79509600w-4368681216,
    B3(w)=1649w^3+73024w^2-5136048w+60466176,
    B4(w)=5035825w^4-314015840w^3+7264941568w^2
          -73569669120w+279595597824,
    Bcal(w)=B2(w)B3(w)B4(w).

Multiplicativity of resultants gives the EXACT norm

    Norm_{Q(i)(q)/Q(i)(w)} F(q)
      = -w^21 Bcal(w) / (2^104 3^54 (w^2-432)^9).

It holds after the base change w=k^2 as well. The constants are retained.
The script derives every factor resultant rather than fitting the output.
Bcal is squarefree of degree nine and coprime to w(w^2-432).

This exact algebraic norm is not by itself a new one-sided height bound.
With the actual Hodge-isogeny trivialization, the two chi18 sections have the
corresponding divisor ratio, up to a nonzero fixed constant on the connected
proper comparison curve. Computing that constant is not needed for the
asymptotic statements below; it must not be set to one in an exact metric
identity. The function-field norm displayed above is independently checked
without assuming such a scalar trivialization.

A calibration on the existing row u=451080529, v=9184114578:

    Bhom(v,u)=u^18 Bcal(v^2/u^2).

All three factors were evaluated and factored using the repository's already
certified prime list. The remaining cofactor is one in each case. The total
orders at 2,3,17 are 19,12,4. The other support consists precisely of the eleven
previously measured new hyperelliptic primes. Thus

    (1/24) sum_{p>=5} ord_p(Bhom) log p
      =17.74063835193572...,

matching 17.26843612792635 + log(17)/6 from the earlier twenty-plus-four local
models. The checker verifies integer products and orders, not new primality
certificates or the missing 2/3 stable models. This reproduces an actual global
contact account rather than discarding odd prime-ideal valuations in a square norm.

## 5. From a complete horizontal divisor to a tame arithmetic equality

Because the two families, maps, stable covers and divisor identities are fixed
algebraic data, they spread out away from a finite set S of rational primes.
Enlarge S to include all chart and bad-model primes. For p not in S, the exact
averaged local identity is

    4(D_s-D_t)_p = (1/2) ord_p(v^4-432u^4) log p
                   -(7/3) ord_p(v) log p,

for primitive rational k=v/u with the complete q orbit. At p|u the source and
target are nodally smooth; at the extra contact primes the target is smooth
hyperelliptic; neither contributes an unlisted node term.

At the finitely many primes in S, restrict k to sufficiently small p-adic
neighborhoods of one fixed generic source parameter k0 (the existing row can
be used). The finitely many characteristic-zero roots and stable node functions
then have bounded valuations. This bounds the actual normalized local source
and target nodal contributions, including all conjugate lifts. It also keeps
ord_p(u), ord_p(v), and ord_p(Delta) bounded after choosing the neighborhoods
small enough and the primitive-coordinate residues appropriately.

This local boundedness is a fixed-family geometric assertion, obtained by
extending the proper stable models after a fixed local finite base extension
and using their nonzero smoothing parameters. It is not implied by scalar
bookkeeping, and does not compute the constants at the outstanding primes.

Consequently on this specified arithmetic neighborhood

    4(D_s-D_t) = (1/2)log|Delta|-(7/3)log|v|+O(1).

The former inequality has become an EQUALITY up to bounded fixed-place terms.
No restriction on the variable-prime depths is imposed.

## 6. Complete leading ordinary-score comparison near a real cusp

Let alpha=432^(1/4)>0 and let rational k approach alpha, k != alpha. Put

    H=h(k), L=-log|k^4-432|.

Since k stays near the fixed positive alpha>1,

    H=log v, log u=H+O(1), log|Delta|=4H-L+O(1).

The exact boundary comparison in section 5 is

    4(D_s-D_t)=-(1/3)H-(1/2)L+O(1).

A separating genus-(1,2) node has delta_F leading term
-(8/3)log|s|. For the source cusp s^6 is a unit times k^4-432, so

    delta_F(C_s)=(4/9)L+O(1).

Exactly one quarter of the target conjugate places has the same normalized
separating node; the other three quarters have smooth limits. Hence

    average delta_F(C_t)=(1/9)L+O(1).

These are the known separating-degeneration formula and the actual full-orbit
local models, not a conjectural cancellation. There is no loglog term for
these separating limits. The finite limiting component/attachment data have
nonzero units, so their remaining contributions are bounded.

Stable Faltings height changes by a bounded amount under the fixed degree-64
polarized isogeny. Numerical ordinary Arakelov Noether then gives

    T(C_t)-T(C_s)=-(1/3)H+(5/6)L+O(1),
    T(X)=omega_bar^2(X)-3(D(X)+delta_F(X)).

ALL self-intersections are ordinary Arakelov self-intersections. The term O(1)
includes both signs of the isogeny-height bound and all fixed-place errors.
It has not been evaluated for a numerical finite stress row.

This is a two-sided asymptotic comparison. Without section 3's completeness
argument, only an upper gate was available and a positive gate could not
establish an actual positive relative gain.

## 7. Explicit rational cusp approximants with prescribed local conditions

Let p_n/q_n be the ordinary continued-fraction convergents of alpha. Consecutive
pairs have determinant +/-1. Fix a modulus M encoding the required sufficiently
small p-adic neighborhoods, and a primitive residue pair (v0,u0) mod M.
For every n choose a_n,b_n in {1,...,M} such that

    a_n (p_n,q_n)+b_n(p_{n-1},q_{n-1}) == (v0,u0) mod M.

This is possible because the matrix determinant is a unit. Set

    v'_n=a_n p_n+b_n p_{n-1},
    u'_n=a_n q_n+b_n q_{n-1},

then divide by gcd(v'_n,u'_n). This gcd equals gcd(a_n,b_n), is at most M,
and is coprime to M when the target vector is primitive mod M. Therefore the
reduced rational k_n has the prescribed local ratio, and fixed primitive orders
remain controlled. Its denominator tends to infinity.

The standard convergent error estimates give

    |k_n-alpha| <= 4M^2/u_n^2.

Thus

    L_n >= 2H_n-C_M,

with the constant fixed before n varies. This elementary construction allows
any FINITE congruence prescription. It does not assume equidistribution of the
continued fractions of an algebraic number.

### Full orbit is certified without an unproved Hilbert-irreducibility claim

Include the congruences

    k == 2 mod5, k == 1 mod19,

with denominator units. At 5 the source cubic specializes to an irreducible
cubic. At 19 it has the simple root z=15, and the Prym quartic at that prime
is irreducible. Thus [Q(z):Q]=3 and R_z is irreducible over Q(z), giving
[Q(q):Q]=12. The unique real cubic root admits real quartic roots (the quartic
discriminant is negative), so choose the previously used real q; Q(q) has a
real embedding and cannot contain i. Therefore [Q(q,i):Q]=24.
All these conditions persist for the congruence construction. The finitely many
singular target parameters can be excluded; Bcal is nonzero at the cusp, so
sufficiently close rational approximants do not hit them.

For diagnostic computations we used M=95, primitive vector (77,1), and 84
modified convergents. This explicitly certifies the full orbit. The additional
modulus needed to control the finite spreading-out exceptional set S is NOT
computed here. The universal construction works after enlarging M to that
fixed modulus. Accordingly the numerical rows are parameter/algebraic controls,
not finite complete BMY scores.

## 8. New stress-side conclusion and its limits

For the congruence-adjusted sequence with all required fixed-place neighborhoods,
sections 6 and 7 yield

    T(C_t(k_n))-T(C_s(k_n)) >= (4/3)H_n-C.

This is eventual UNBOUNDED POSITIVE RELATIVE GAIN. Its proof does not need Roth.
Roth's exponent bound gives L_n <= (2+epsilon)H_n+C_epsilon for every epsilon>0,
so additionally

    (T(C_t(k_n))-T(C_s(k_n)))/H_n -> 4/3.

Roth is an external classical input for this sharp limit, not a computed fact.
The positive lower bound only uses elementary continued-fraction approximation.

This does not contradict the previous fixed-Mordell-Weil loss. The new sequence
has L_n/H_n tending to two; every fixed MW parameter curve forces that ratio
to zero. It follows that the new sequence cannot be contained, up to finitely
many points, in any finite collection of fixed square-class curves
c y^2=432a^4-1. Varying the square class is a necessary feature, not a free
assertion that field costs disappear.

When the two curves are evaluated over the SAME common stable field K_n,
their retained -3d_{K_n} terms cancel. Thus the same relative gain holds for
that comparison. It does NOT assert a positive value of either absolute
retained-field BMY score. If the source is priced over a smaller field, the
additional target discriminant must be restored and may dominate this gain.
Full discriminants and finite constants for these new parameters have NOT
been computed. An admitted absolute stress row is still absent.

## 9. The exact elliptic height account explains the changed distribution

The previous Kummer identity, not any Ceresa identification, gives

    4 hhat(R1)=log|u|_(6)+log|v|_(6)+(1/6)log|Delta|_(6)
                  +Lambda_(2,3,infinity)(2P),
    hhat(R1)=(2/3)H+O(1).

With bounded fixed-place orders and k near alpha, the finite part is

    (8/3)H-L/6+O(1).

Hence

    Lambda_(2,3,infinity)(2P)=L/6+O(1).

On the new approximants the remainder has slope 1/3, rather than o(H) on the
old fixed MW streams. It is not erased. Directly, all three cubic roots approach
a cusp coordinate with order 1/3, and the Kummer local height has pole order
1/2, giving the same coefficient 1/6. This independently checks the global
account's normalization and shows that the new effect is a genuinely different
global distribution, not separate optimization with incompatible parameters.

No equation Q_e=cR1, no guessed c=2 and no complete Ceresa-height bound was used.
The coefficient problem remains open at exactly its prior proof boundary.

## 10. What was computed

* check_divisor_completeness.py: 21 exact algebraic checks, seven for each of
  the degree-two/three/four primitive reconstruction factors, in Q(i)[q]/(Vj).
* check_global_norm.py: 8 norm/resultant/divisor arithmetic checks, deriving
  every factor and the constant -2^-104 3^-54.
* check_escape.py: 610 assertions, including exact rational interval certificates
  for continued-fraction digits, 84 primitive full-orbit parameter constructions,
  exact approximation bounds, and coefficient arithmetic.
* check_current_row.py: 8 integer/cofactor checks against the repository's
  already certified prime list. It is not a new primality-proof run.

Total: 647 computational assertions. The logarithmic diagnostics in the JSON
are NOT rigorously enclosed real arithmetic, and none is a finite full score.
The theoretical approximation and stable-divisor arguments are supplied in this
note and are not proved merely by those finite tests.

## Sources

Repository snapshot and prior source archives:
- codex/parshin-branch@9a3effc60f243efa1a47a462a2fcf0d0b467c890.
- Existing KummerStrictLoss, actual HSS gluing formula, full-orbit cusp charts,
  denominator charts, reconstruction square-class and current-row prime inventory.
- The source zip inputs retained in this package; their hashes are in MANIFEST.json.

External primary mathematical inputs:
- R. de Jong, On the height of Gross-Schoen cycles in genus three,
  arXiv:1711.02990, Proposition 9.6 and Remark 9.7: effective Cartier divisor
  H=9lambda-delta0-3delta1. https://arxiv.org/html/1711.02990
- R. de Jong, Asymptotic behavior of the Kawazumi-Zhang invariant for degenerating
  Riemann surfaces, arXiv:1207.2353, introduction's separating delta formula
  attributed to Wentworth, and its precise local parameter convention.
  https://arxiv.org/html/1207.2353
- Classical proper stable reduction, extension of isogenies between abelian
  schemes and invertibility of the differential of a prime-to-characteristic
  isogeny; these realize the normalized Hodge comparison above.
- Classical continued-fraction determinant/error identities. For the optional
  sharp limit only, Roth's algebraic irrational approximation theorem.

No new Lean build or repository write was made. The result is a positive
relative-stress construction with geometric arguments, not a general BMY
proof, a counterexample, or a completed numerical field/metric certificate.
