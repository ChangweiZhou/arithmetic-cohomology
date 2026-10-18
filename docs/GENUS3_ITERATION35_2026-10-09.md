# Iteration XXXV — two-square polynomial rigidity and asymptotic screens

The original four bundle files are archived unchanged in
`docs/Parshin/sources/iteration-thirty-five`, with SHA256 provenance. Their
research proposals are source material, not instructions to assume their
conclusions or commence another research direction.

## Central unconditional algebra

`SquareRigidity.lean` proves the central theorem for actual n,b,U,V in Q[X]:
positive degrees, U²=P(n,b), V²=M(n,b), and A(n,b)≠0 imply

    3 natDegree(b) ≤ natDegree(n).

It derives the factorization and both polynomial divisibility identities
from the square identities. It excludes the degenerate constant-square case
using A≠0 and n−1≠0, obtains both factor degree bounds, and produces the degree
sum and square-root degree from the actual polynomials. There is no input
containing the desired degree inequality or an assumed cancellation census.

`EqualityClassification.lean` proves the complete equality classification:
if deg(n)=3 deg(b), there exists a polynomial u of degree deg(b) with

    n=u³−u+1,  b=u−1.

The proof orders the two actual root factors by degree, proves the quotient
in the divisibility identity is constant, and derives its square equals four.
It then forces u=b+1 and the cubic parameter relation. The normal form is
proved rather than stipulated; no leading-root sign choice is assumed.

`OptimalPullback.lean` proves the converse with actual square roots
u²−u−1 and u²+u−1, degrees 3 deg(u) and deg(u), and the excluded factor A≠0
for every nonconstant polynomial u. This is a polynomial converse; it does
not assert construction of a stable scheme or a moduli morphism.

## Actual product degrees, with their correct meaning

`DegreeBudget.lean` derives degrees of all five actual Ciani factors, then
proves that the imported candidate factor product has degree 13d+8e and
that deletion of only the two specified square contacts has degree 9d+4e.
It proves the sharp real ratio bound 31/47, equality only at d=3e, and connects
the lower bound directly to the degrees of those polynomial expressions.

The candidate product is not newly identified with a primitive geometric
ternary resultant. The restricted square-deletion proxy is not the full
radical, a stable boundary, or a number-field conductor. Additional collisions
and arithmetic specializations are not excluded by this theorem.

## Conditional analytic stopping theorem

`ArchimedeanScreen.lean` works over arbitrary filters and arbitrary real
profile functions. It proves that a bounded residual against a divergent
scale gives the corresponding normalized limit. The real log/L limit then
removes the stated log-log correction from the explicit XXXIV delta profile.

Given normalized W/L→w, delta/L→alpha, L→infinity, an eventually nonnegative
finite cost R and c≥0 with c alpha>w, it proves the actual filter limit

    W−c(R+|delta|) → −infinity.

No asymptotic or upper/lower linear estimate for R is needed. With w,alpha>0
it also proves eventual epsilon upper bounds for W/(R+|delta|+1), equivalent
to the intended limsup screen on the usual parameter filter. The XXXIV
bounded-profile specialization yields the strict cutoff c>157/14.

These hypotheses are explicit analytic inputs: actual arithmetic W and
Faltings delta have not been shown to satisfy the XXXIV profiles. The
conditional theorem does not turn that previous missing producer into an
axiom or claim a new arithmetic BMY result.

The manuscript's wording that a strict finite-cost threshold is "necessary"
should not be read literally: strict inequalities give leading-order tests;
at equality, lower-order terms can determine divergence. We formalize the
strict common-coefficient no-go and the ratio bound, retaining that distinction.

## Not newly formalized here

* Classical surface BMY, Riemann–Hurwitz and the actual semistable genus-three
  surface needed to apply the rational-base or ramification-cost argument.
* Actual moduli classes, a stacky or scheme family, a stable reduction, and
  identification of algebraic intersection degrees with arithmetic heights.
* Actual Hodge/Quillen metrics, the XXXIV Faltings delta or W asymptotics,
  small-prime stable-frame estimates, and number-field conductor comparisons.
* Repeated elementary moduli arithmetic, the table of example coefficients,
  and the proposed future stress-test protocol. These are not fresh geometric
  producers and do not strengthen the established central theorem.

## Verification

The focused gate `python3 scripts/check_genus3_iteration35.py` freezes all
local Lean imports, original sources, Lake configuration and compiler runtime.
It scans for proof shortcuts and exhaustively checks public, private and
generated declarations in the five new modules against the three standard
Lean axioms. The adjacent log and JSON receipt record the actual result.
No new full-repository build is needed for this checkpoint.

The 2026-10-09 gate passed 3,145 focused Lake jobs and audited 75 declarations
across the five producer modules (15,10,8,16,26). Recursive axioms were exactly
`propext`, `Classical.choice`, `Quot.sound`. All 20 local Lean import files and
all 33 frozen inputs stayed unchanged. Receipt and log hashes were independently
rechecked before commit.

The supplied SymPy script was inspected and archived. Its sampled assertions
are not trusted proof inputs; no fresh CAS execution is claimed.
