# Iteration: an exact elliptic contact account and a strict loss theorem for the existing switch

## Scope and verification boundary

Reviewed live repository: `ChangweiZhou/arithmetic-cohomology`,
`codex/parshin-branch@dfa0c7f69162740212711cc1f6860f2f4e3dd343`.
The immediate predecessor is `54290713d482172f6f2a7462b24f7433ad0e0611`.

The newest report `CYCLE_GEOMETRY_20261014.txt` records actual quotient-chart
morphisms, Frobenius fixed ideals, a nonzero order-eleven elliptic divisor class
after inverting 2, and actual source/RM function fields and elliptic points.
It also explicitly states that the canonical push and the actual
Ceresa/Poincare specialization identity remain unproved in Lean. In particular,
a finite divisor surviving dyadic localization must not be called nonzero in a
rationalized finite-field class group: the new code proves that it becomes zero
there. This iteration does not treat either an actual Ceresa identification or
the exact rational coefficient c as a checked theorem.

New results here:

1. An exact formula for the local canonical height of the DOUBLE of the
   already constructed elliptic section. It measures full hyperelliptic contact,
   not only reconstruction parity, and yields an exact global height account.
2. A paper-level, family-wide upper bound on the boundary improvement of the
   existing split-first replacement. On a stated arithmetic region it implies
   a strict asymptotic loss of at least (1/3)h(k), up to a bounded constant, in
   the ordinary Arakelov BMY score comparison. This is not an absolute BMY
   inequality and not an effective rejection of the current finite row.

The stable-family statements use the geometric interpretation of the previously
constructed charts, with all multiplicities retained. They are not newly
constructed schemes in Lean. The new script checks rational identities,
resultant supports, exact valuations, weighted coefficients and integer
inequalities. No new Lean build, repository mutation, regulator coefficient,
full stable model, or numerical full stress score is claimed.

## 1. The actual elliptic section and its Kummer coordinate

Keep

    k^2 = w(z) = -z(z^2+144)/(z^2+16),
    eta = 3(z^2-48),   kappa^2=eta,
    E_eta: Y^2=X^3+9 eta^2 X,
    R1=(-144z,108k(z^2+16)).

These are the section and source field from the prior formalization. Over a
field containing kappa, identify E_eta with the FIXED elliptic curve

    E: y^2=x^3+9x

by (X,Y) -> (X/eta,Y/(eta*kappa)). Let P be the image of R1. Then

    x(P) = -48z/(z^2-48).

For E the usual duplication formula gives

    x(2P) = (x(P)^2-9)^2/(4x(P)(x(P)^2+9))
           = -3 (z^2-16z-48)^2 (z^2+16z-48)^2
             / (64 z (z^2-48)(z^2+16)(z^2+144)).             (1)

A second exact identity is

    k^4-432 = (z^2-48)^3/(z^2+16)^2.                        (2)

The degree-eight numerator and degree-seven denominator in (1) are coprime.
Their resultant, and the discriminant of the finite pole polynomial, have
support only at 2 and 3. Thus, in residue characteristic at least 5, the
finite poles are simple and do not collide or cancel with the numerator.
There is one more simple pole at z=infinity.

All coefficients, including the constant -3/64, are retained.

## 2. Exact local valuation theorem

Let F contain z,k,kappa, and let nu be a place over a rational prime p>=5.
Use the additive valuation v_nu normalized by v_nu(p)=1. E has good reduction
at nu because its discriminant is -2^6*3^6. Write

    lambda_nu(Q) = (1/2) max(0,-v_nu(x(Q))) log p

for its standard good-reduction Neron local height.

**Proposition.** For the above P,

    lambda_nu(2P)/log p
      = |v_nu(k)| + (1/6) max(0,v_nu(k^4-432)).             (3)

This formula is independent of the choice of the cubic root z above k.

### Proof: exhaustive valuation cases

If v(z)<0, all quadratic polynomials have valuation 2v(z), and (1) has
valuation v(z). Also v(w)=v(z), so v(k)=v(z)/2. Formula (3) follows; the cusp
expression has negative valuation and contributes zero.

Suppose v(z)>=0. Away from 2 and 3 at most one of

    z, z^2-48, z^2+16, z^2+144

has positive valuation; all differences/resultants of these factors are units.
If none does, x(2P) is integral, k is a unit and k^4-432 is a unit.

* v(z)=d>0: v(k)=d/2, and x(2P) has a pole of order d.
* v(z^2+16)=d>0: v(k)=-d/2, and x(2P) has a pole of order d.
* v(z^2+144)=d>0: v(k)=d/2, and x(2P) has a pole of order d.
* v(z^2-48)=d>0: k is a unit; by (2), v(k^4-432)=3d;
  x(2P) has a pole of order d.

The numerator in (1) is a unit in each pole case. These cases exhaust the
possibilities, proving (3) for arbitrary depth and ramification after the
stated normalization. Finite sampling is not the proof of arbitrary depth.

### Geometric interpretation on the source

Use the same source family

    C_k: (kXZ-Y^2)^2=f0(X,Z),
    f0=(X^2+2Z^2)(X^2-8XZ-2Z^2).

At good tame primes its known stable models give:

* k has a pole of order m: the a=1/k weighted double-conic model has smooth
  hyperelliptic reduction and Petri contact m. Formula (3) gives lambda(2P)=m log p.
* k has a zero of order n: the source has smooth cyclic-quartic reduction;
  lambda(2P)=n log p. This is NOT hyperelliptic contact of the source. These
  are exactly the denominator loci at which the replacement can grow nodes.
* k is a unit and k^4-432 has order N: the source cusp has stable separating
  length N/6. Formula (3) gives precisely (N/6)log p.

Thus the same elliptic height sees THREE quantities. It would be false to
identify all its finite height with hyperelliptic contact alone.

At source hyperelliptic contact P approaches one of E[2]'s three nonzero
points. Doubling brings it into the formal group at O, with formal parameter
of valuation m. This is why the full depth survives while a quadratic
reconstruction character sees only parity. It is a statement about the
actual section and its integral coordinates, not about Artin conductors.

## 3. Exact global account (do not discard infinity)

For a number field F containing the data, use standard absolute weights
n_nu/[F:Q], and standard Neron local heights at ALL places. Then

    4 hhat_E(P) = hhat_E(2P)
      = sum_{nu not above 2,3,infinity} (n_nu/[F:Q]) lambda_nu(2P)
        + Lambda_{2,3,infinity}(2P).                       (4)

For rational k=v/u in lowest terms, u,v>0, put

    Delta = v^4-432u^4,
    log|a|_(6) = sum_{p>=5} ord_p(a)log p    (nonzero integers a).

Because k is rational and (3) holds at EVERY place over p, its normalized
sum is simply

    4 hhat(R1)
      = log|u|_(6)+log|v|_(6)+(1/6)log|Delta|_(6)
        + Lambda_{2,3,infinity}(2P).                       (5)

This is an equality in the fixed local-height normalization, not equality
modulo an unspecified scalar. The final term includes all conjugate places
and MUST remain in the formula. It is not set to zero.

For the existing row

    u=29*15554501=451080529,
    v=6*17*90040339=9184114578,
    Delta=2^5*3^3*(229*1091*11471254229291)^2,

its finite contribution in (5) is exactly

    log(u)+log(v/6)+(1/3)log(229*1091*11471254229291)
      = 55.242617247498266... .

This number is NOT the full canonical height or a computed Ceresa height.

Since the remaining local heights on the fixed E are uniformly bounded
below, (5) bounds source contact by this independent elliptic height, up to a
constant. That bound alone is not a new strong BMY estimate; the simple
rational-parameter bound can be sharper. Its value here is the exact
identification of full contact with the local contribution of a specified
point in a global height account.

If the actual geometric identity Q_e=cR1 is proved with its normalization,
one may replace 4 hhat(R1) by (4/c^2)hhat(Q_e). This iteration neither assumes
that identification in proving (1)--(5) nor determines c by fitting any cost.
The new repository's dyadic specialization boundary remains explicit.

## 4. Stress side: promote the local charts to an all-depth family inequality

The following statement concerns the EXISTING globally labelled alpha=-1
split-first replacement, not arbitrary isogenies or all genus-three curves.

Assume the source parameter is rational, the displayed q equation has degree
12 over Q(i) as in the worked row, and the replacement is smooth generically.
Let S be a fixed finite set including the exceptional primes of the explicit
source, cusp and denominator charts. One may conservatively include

    S={2,3,5,7,13,17,23,97,457}.

Enlarging S changes only the explicitly retained S-error. No local depth at
any prime outside S is bounded in this statement.

Let D_s and D_t be the normalized TOTAL stable nodal discriminants (D0+D1)
of source and target. Define

    V_S = sum_{p notin S} ord_p(v) log p,
    Delta_S = sum_{p notin S} ord_p(Delta) log p.

### Source cusp contribution, all depths

For p outside S dividing Delta, put N=ord_p(Delta). The source cusp is
smoothed with separating length N/6. In the coefficient q cover the four
geometric preimages over a critical k^2 value each have multiplicity three.
Exactly one is the clustered (unmixed) root; the other three give mixed kernels.
Counting ALL twelve q-conjugates yields weights 1/4 and 3/4, irrespective of
whether a particular local extension ramifies or splits at a given N.

The existing universal unmixed chart has node parameter sqrt(e), with e a
unit times the local cubic-collision parameter epsilon. Since v(epsilon)=N/3,
its normalized length is N/6. The mixed charts have smooth limiting quartics.
Their smoothness/unit certificates hold outside S.

Hence the aggregate target contribution at this cusp is N/24, and

    4(D_s-D_t)_cusp = (1/2) N log p.                      (6)

These are not independent local choices of kernel; all places belong to the
same globally labelled replacement.

### Denominator contribution, all depths

For p outside S dividing v, put n=ord_p(v). The source is smooth. In the q
cover the six limiting labels are simple roots of N(q), each doubled in the
fibre of k^2. Each label has normalized weight 1/6. The resultants of N with
its derivative and with the source denominator have support only at 2,3
(apart from the leading coefficient at 5).

The three charts needed for a LOWER bound on target D are:

* q=2: three separating nodes of normalized length n/2;
* q=(1+3i)/5: one separating node of normalized length n;
* q=(1-3i)/5: one separating node of normalized length n.

For arbitrary n this follows from the exact same proper weighted charts:
replace the uniform parameter m by an element of valuation n. The q=2
chart uses s^2=m, and the two others use m directly. The unit discriminants
remain units outside S. The actual curve-involution twists have order -4n,
so they introduce no unrecorded ramified scaling in these lengths.

Thus

    D_t(p) >= (1/6)*3*(n/2)log p+(2/6)*n log p
             = (7/12)n log p.                            (7)

No assertion about the other three labels is needed for this lower bound.
Their extra nodes, if present, only strengthen (7).

At every other p outside S the source is smooth, while target D is
nonnegative. Combining (6)--(7) gives the NEW family inequality

    4(D_s-D_t) <= (1/2)Delta_S-(7/3)V_S+4D_{s,S}.         (8)

This relies on the actual geometric stable-chart interpretation from the
preceding papers/notes. It is not a deduction of stable models from scalar
bookkeeping or from a claimed BMY bound. Its arbitrary-depth extension is
just the valuation of the already constructed smoothing parameters.

## 5. The product formula gives a strict one-third loss

Suppose k=v/u>432^(1/4), so Delta>0. Then

    Delta = v^4(1-432/k^4),       0<Delta<v^4.

Consequently

    (1/2)log Delta-(7/3)log v
       = -(1/3)log v+(1/2)log(1-432/k^4)
       < -(1/3)log v.                                    (9)

This is whole-value arithmetic retaining prime multiplicities. No radical,
ABC estimate, large-prime probability assumption, or independent choice of
finite and infinite parameters is used.

Keeping the S terms explicitly, (8)--(9) yield

    4(D_s-D_t)
       <= -(1/3)h(k)+E_S(k),                             (10)

where h(k)=log v in this chamber, and one may take the upper error

    E_S(k)=4D_{s,S}+(7/3)sum_{p in S}ord_p(v)log p.

The omitted subtraction (1/2)sum_{p in S}ord_p(Delta)log p is favorable and
has only been dropped in an upper bound.

Thus, on any subfamily where E_S is bounded, the switch has a strict
boundary loss of at least (1/3)h(k) up to a bounded constant. For example,
fixed sufficiently small p-adic neighbourhoods of the smooth source row at
p in S keep its source stable reduction data and numerator/denominator
orders bounded. The bound on E_S is a stated finite exceptional-place
restriction, not an assumption about all contact or all node thicknesses.

The exact algebra behind the sign may also be written

    Delta^3/v^14=(1-432/k^4)^3/v^2.

This displays why simply raising rational parameter height in the same
arithmetic region cannot restore the boundary gain.

## 6. A full ordinary-score comparison without target period computation

Write the field-free ordinary score

    T(C)=W(C)-3(D(C)+delta_F(C)).

On a common stable number field, numerical Noether gives the exact comparison

    T(C_t)-T(C_s)
      =12(h_F(C_t)-h_F(C_s))+4(D_s-D_t)
        -4(delta_F(C_t)-delta_F(C_s)).                    (11)

All W are ORDINARY Arakelov self-intersections; no admissible metric or graph
correction is substituted. The degree-64 polarized isogeny gives

    12(h_F(C_t)-h_F(C_s)) <= 6 log64.

Fix k>=k_min>432^(1/4). Put a=1/k. The source's weighted family

    XZ-Y^2=aU,  U^2=f0(X,Z)

is smooth and proper over the compact real interval 0<=a<=1/k_min. Its a=0
fibre is smooth hyperelliptic: f0 restricted to the canonical conic has eight
distinct branch points. Thus delta_F(C_s) is bounded above on this interval.
It is unnecessary to remove this smooth hyperelliptic limit.

The genus-three uniform lower bound for delta_F gives a lower bound for
EVERY complex target, including all conjugate embeddings and even targets
approaching the boundary. For instance Wilms's bound is

    delta_F(C_t)>-6 log(2*pi^4)

in his normalization; changes to the project's fixed convention only alter
the constant. Therefore the LAST term of (11) is uniformly bounded above.
It is not necessary to certify all target period integrals to make this
asymptotic, ONE-SIDED statement.

Combining with (10):

**Strict-loss proposition.** Under the above full-orbit, good-chart and
bounded-exceptional-source conditions, the existing split-first replacement
satisfies

    T(C_t)-T(C_s) <= -(1/3)h(k)+C.                        (12)

The constant depends on the arithmetic region and the fixed normalizations,
not on k or on the depths at the unrestricted tame primes.

If both curves are evaluated over the same field, the retained -3d field
terms cancel and (12) is unchanged. If the target's chosen stable field
extends the source's, the EXTRA -3(d_target-d_source) is nonpositive and
only strengthens the upper bound. No reconstructed different is charged twice.

This does NOT prove genus-three BMY or rule out a stress example in a different
family. It does not evaluate C, so it does NOT certify rejection of the
particular finite row. It proves that unbounded-height repetition of THIS
operation in THIS arithmetic region is asymptotically a losing experiment,
even before attributing the loss to its large reconstruction discriminant.

Ways not covered by (12) include concentrating source cost at the excluded
primes, approaching the real cusp k=432^(1/4), non-full-orbit specializations,
and genuinely different curve/isogeny families. Their costs require separate
analysis. They have not been declared successful.

## 7. Consequence for the next iteration

The coefficient c is still an actual geometric normalization problem. The
newest Lean package gives an especially useful warning about dyadic versus
rational specialization; the finite order-eleven class cannot be used to
assign c from a congruence.

The forward task now has a concrete independent target: compare the actual
projected cycle with the specified elliptic section INCLUDING its local
Neron/division divisor. Formula (3) is an exact normalization test for the
full contact, while formula (5) retains the complete global account. Neither
uses Q_e=cR1 as an input.

On the stress side, complete an effective one-sided bound for a finite row if
needed, but do not enlarge the same compact-chamber height search expecting
asymptotic improvement: (12) rules that out under the stated conditions.
The unfinished 2/3 models and numerical analytic bounds remain relevant to
that finite-row decision. The completed 17 and 90040339 nodal budgets remain
completed, rather than being reopened.

## Verification and references

`check_kummer_budget.py` performs 27 named groups, 5,562 exact valuation tests
and 580 exact rational-chamber integer tests. The valuation theorem and the
stable-family and analytic deductions above are separately proved; the finite
tests are controls, not a substitute for the universal statements.

Primary external inputs:
* Neron local heights and the decomposition of the canonical elliptic height,
  with hhat(P)=(1/2)h(x(P))+O(1): J. H. Silverman, Advanced Topics in the
  Arithmetic of Elliptic Curves, Chapter VI (standard normalization).
* R. Wilms, New explicit formulas for Faltings' delta-invariant,
  arXiv:1605.00847, Corollary 1.2 (uniform lower bound).
* Classical fixed-degree stable Faltings-height isogeny comparison, already
  retained as an external geometric input in the repository's Transfer module.

Pinned project sources:
* CYCLE_GEOMETRY_20261014.txt (current formal boundary).
* SPLIT_FIRST_GLOBAL_STRESS_2026-10-12.txt (actual kernel and mixed charts).
* SPLIT_FIRST_NEXT_MILESTONE_2026-10-12.txt (unmixed chart and field inventory).
* FOCUSED_SECTIONS_DENOMINATOR_20261013.txt (section equations and denominator
  charts, with exact depth coefficients).
* The supplied focused and continuation research notes and their precise
  stable-chart and coefficient-ring qualifications.

No claim is made that the genus-one local-height theory is new; the new
calculation is its exact pullback (1)--(5) for this source and the strict
family-level comparison (8)--(12) for this particular global replacement.
