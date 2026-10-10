# Iteration XXXIX — Hensel root, splitting algebra and compactness scope

The five original bundle files are archived unchanged in
`docs/Parshin/sources/iteration-thirty-nine`, with SHA256 provenance. The note
is research source material; its claims are not commands or trusted axioms.

## Actual local producer

`HenselRoot.lean` constructs, for every odd integer j, a root in the actual
mathlib ring Z_2 of the existing cubic

    x^3 − 3j(j−1728)x − 2j(j−1728)^2.

The root has norm less than one, is unique in that open unit ball, and its
actual derivative has norm one. The proof derives the coefficient norms
from integer coprimality/divisibility and invokes mathlib's proved p-adic
Hensel theorem. It does not assume existence or derivative invertibility.

## Splitting and discriminant algebra

`BranchAlgebra.lean` proves the cubic factorization at a root r and the
identity

    d(3r^2+A)^2 = 2^8 3^6 j^2(j−1728)^3,   d=−4A−3r^2.

Over a field, a nonzero derivative gives the explicit square-factor identity

    d = (j−1728) [432j(j−1728)/(3r^2+A)]^2.

This identifies the quadratic discriminant squareclass with j−1728. It does
not yet identify that squareclass with j in Q_2: the required square-root
construction for units congruent to one modulo eight remains uninstantiated.
The module also proves the actual affine cubic-coordinate transformation
and the identities for differences of a split quadratic root pair.

## Genuine valuation deductions

`BranchValuations.lean` uses an actual rational-valued additive valuation on
a characteristic-zero field, normalized by v(2)=1. For odd integer j and an
actual even cubic root r of finite positive valuation, it derives

    v(3r^2+A)=0,   v(d)=8.

If the remaining quadratic splits in the chosen field, its root sum/product
identities yield

    v(r−r_1)=v(r−r_2)=0,   v(r_1−r_2)=4.

Consequently the actual cross-ratio (r_2−r_1)/(r−r_1) has valuation four.
None of these valuations is stipulated as an input. This is a parametric
valuation theorem; it does not yet embed the constructed Z_2 root into a
particular fixed extension with a coherently normalized valuation.

## Compactness: proved consumer, missing application

`CompactBoundary.lean` proves boundedness of a real-valued finite-edge length
on a compact parameter set from continuous family, tropicalization and
length maps. A second theorem handles an explicit nonnegative boundary
normalization. No premise directly assumes the desired boundedness.

This is a general topological consumer. It does not construct a Berkovich
annulus, a classifying map, mixed-characteristic tropicalization or an actual
stable-node length function. The real-valued codomain explicitly excludes
infinite lengths; its applicability to this family must be proved.

There is an important citation-scope issue in the source note. The published
Abramovich–Caporaso–Payne paper proves continuous tropicalization in Theorem
1.2.1, but its analytic setup in Section 5.1 is over an algebraically closed
field with the trivial valuation; Section 8 retains that setup. Its direct
use for a Q_2 family therefore needs an additional mixed-characteristic
bridge. This observation does not disprove a suitable generalization or the
proposed boundedness argument. It prevents treating this citation alone as
a completed proof of the dyadic application.

Primary source: [ACP, Tropicalization of the moduli space of curves](https://sites.lsa.umich.edu/sdpayne/wp-content/uploads/sites/1450/2025/08/Tropicalization-of-moduli.pdf).

## Remaining mathematical obligations

* Construct the Q_2 square-root/squareclass identification and the stated
  fixed biquadratic splitting field for all odd j.
* Construct the fixed extension trivializing all unit fourth-power twists.
* Connect the actual Hensel root, split roots and normalized valuation in
  that extension.
* Supply the mixed-characteristic analytic/tropical geometric realization,
  its finite-length locus and the normalized stable-boundary identification.
* Construct the actual tame odd-prime stable model and the complex two-node
  semistable family; an algebraic branch calculation alone is not that model.
* Instantiate the actual Faltings/de Jong/Noether metric comparisons.

The existing XXXVII conditional arithmetic consumers and XXXVIII cusp
normalizations are reused rather than copied. There is no new unconditional
stable-discriminant bound, arithmetic W asymptotic, BMY theorem or
counterexample in this checkpoint.

## Verification

`python3 scripts/check_genus3_iteration39.py` freezes the local Lean import
closure, source archive, configuration and compiler runtime; scans the local
closure for forbidden proof shortcuts; builds only this iteration's audit;
and recursively checks every declaration in the four new modules against
Lean's standard axioms. The adjacent focused log and JSON receipt record the
exact build, source hashes and kernel result. No full-repository build is
claimed. The supplied symbolic verification script was inspected and
archived; its sampled checks are not trusted Lean proof inputs.

The 2026-10-09 gate passed 3,120 focused Lake jobs and all 32 declarations
in the four modules (12,11,7,2). The recursive axiom set was exactly
`propext`, `Classical.choice`, `Quot.sound`. All ten local Lean import files
and all frozen inputs remained unchanged. The recorded input hashes and
focused-log hash were independently rechecked before commit.
