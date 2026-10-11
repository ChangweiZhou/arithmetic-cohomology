# Iteration XXXVIII — exact dyadic cross-ratio rigidity

The three original bundle files are archived unchanged under
`docs/Parshin/sources/iteration-thirty-eight`, with SHA256 provenance. The
research note is mathematical source material, not an instruction to assume
wild stable reduction or new arithmetic comparisons.

## Main theorem from an actual valuation

`DyadicRigidity.lean` works with an actual mathlib additive valuation

    v : AddValuation K (WithTop Q),  v(2)=1,

on a characteristic-zero field. It proves the exact trichotomy for the
existing Legendre rational function when v(J(lambda))=0:

    (v(lambda),v(1-lambda)) = (4,0), (0,4), or (-4,-4).

This gives the three mutually exclusive ordered cusp cases, including the
second valuation at the infinity cusp. The proof derives the unequal-value
ultrametric cases directly from `AddValuation` operations. Nonzero quantities
have finite rational values; the valuation equation is derived from the
actual cross-multiplied rational function, including v(256)=8. None of the
cusp valuations or the numerical valuation equation is an assumed output.
The unit condition also proves that lambda avoids 0 and 1.

This is a parametric theorem about any such genuine normalized valuation.
It does not construct a valuation or a particular finite extension of Q_2;
it applies once the normalized valuation on the chosen field is supplied.

## Odd integers and algebraic solutions

`OddUnits.lean` proves that valuations of natural and integer casts are
nonnegative and that every odd integer has valuation zero under v(2)=1.
Thus J(lambda)=j with j an arbitrary odd integer yields the full trichotomy
without assuming v(j)=0 or separately assuming lambda avoids the cusps.
It covers negative odd integers as well as positive ones.

The existing degree-six Legendre polynomial is evaluated in the actual
characteristic-zero field via `aeval`. Its nonzero degree and the rational
function equation prove `IsAlgebraic Q lambda`. The field-valued solution is
not stipulated to be algebraic merely to obtain the conclusion. This does
not construct the Q_2 extension or its ramification data.

## Exact unit-coordinate normalization

`CuspCharts.lean` derives the finite inverse valuation from the actual
multiplicative identity and proves v(16)=4. The ordered cusp conclusion is:

    lambda=16t, or lambda=1−16t, or lambda=(16t)^(-1), with v(t)=0.

It also constructs a representative among lambda,1−lambda,lambda^(-1) that
preserves J and satisfies valuation pair (4,0), using the already proved
Legendre symmetries. An odd-integer J corollary connects this directly to the
unit-coordinate statement. These are exact field-coordinate normalizations;
they are not a construction of a glued integral cover or a semistable model.

## Existing results reused; geometric obligations remain

The quotient discriminant, Legendre polynomial degree and basic J symmetries
were already proved in XXXVII and are imported. The conditional Noether
log-log cancellation and full archimedean-cost identity in
`IterationThirtySeven/NormalizedBudget.lean` already cover the final arithmetic
paragraph of this note, so they are not copied into new arithmetic modules.

The following remain uninstantiated:

* A simultaneous wild semistable/stable model of the degree-four Clover cover
  in residue characteristic two, with its minimal extension and Galois data.
* Its actual stable nodes, their thicknesses and the normalized total boundary.
* A uniform bound on the actual stable dyadic discriminant. The fixed-depth
  cross-ratio theorem alone supplies no such bound.
* Comparison with the arithmetic Noether boundary, actual Hodge/Faltings
  metrics and analytic profiles, and absence of odd-prime stable boundary.

Consequently there is no new unconditional arithmetic W asymptotic, BMY
inequality or counterexample in this checkpoint.

## Verification

`python3 scripts/check_genus3_iteration38.py` performs the focused build,
exhaustive private/public/generated declaration kernel audit and recursive
axiom check. It freezes the full local Lean import closure, original bundle,
Lake configuration and compiler runtime and verifies unchanged input hashes.
Only the standard Lean axioms propext, Classical.choice and Quot.sound are
permitted. The adjacent build log and JSON receipt record the exact result.
No new full-repository build is needed.

The 2026-10-09 gate passed 3,108 focused Lake jobs and all 30 declarations
in the three new modules (11,5,14). The recursive axiom set was exactly
`propext`, `Classical.choice`, `Quot.sound`. All seven local Lean import files
and all 19 frozen inputs remained unchanged. Input and log hashes were
independently rechecked before commit.

The supplied SymPy script was inspected and archived. Its sampled symbolic
checks are not trusted proof inputs, and no fresh CAS execution is claimed.
