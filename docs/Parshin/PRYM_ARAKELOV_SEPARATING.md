# Separating residual-Arakelov metric: verified scope

Input: `g3_separating_arakelov_metric_2026-10-07.md`, supplied by the user. Baseline: `9548c2c497e8b10a0f0dddf5f2dbfeb7fa559fb7`. This iteration formalizes the graph, integration, matrix and local asymptotic deductions. It does not install Faltings's actual Green/reference comparison, relative curve cohomology, or actual Prym families as new axioms.

## Main local conclusion and its inputs

For the prescribed **residual-Arakelov conformal L2 metric with unrenormalized residual area**, the conditional matrix realization gives

    log norm(det F) = (4/3)L + O(1),
    log norm(det E) = (135/2)log L + O(1),
    B_infty = -log norm(det F)+(2/63)log norm(det E)
            = -(4/3)L+(15/7)log L+O(1) -> -infinity.

The source expansion is derived from an actual graded Gram congruence and a normalized matrix limit with positive real determinant. The target expansion is derived from a two-sided Hermitian form bound, not supplied as a determinant or log-norm hypothesis. `separating_arakelov_budget_from_grams` connects those two matrix producers to the local budget sign. It is a theorem about the supplied actual matrices; their identification with the geometric Hodge families remains unproved.

If the quotient-profile realization also supplies log norm(det F_quot) = (3/2)log L+O(1), then

    psi = log norm(det F_prescribed)-log norm(det F_quot)
        = (4/3)L-(3/2)log L+O(1) -> +infinity.

Thus bounded psi is not the relevant condition for this metric convention. The prescribed metric can have a divergent comparison while the direct local budget tends to minus infinity. This is neither a global arithmetic degree statement nor a claim about banana, K4, further component degeneration, or a Quillen metric.

## Proof map

| Module | Actual new proofs | Inputs that remain visible |
|---|---|---|
| MetricConvention | Cancellation of one residual metric factor for quadratic forms; cancellation of both for one-forms; Gram integral identity; cylindrical scalar Jacobian cancellation; integral rescaling | Identification with the geometric metric and coordinate measure. The polar scalar identity does not itself construct a manifold change-of-variables theorem. |
| GreenModel | Actual single-edge Laplacian, unique normalized Green columns, positive off-diagonal sign, bridge interpolation cancellation, adjunction coordinate consistency, exponent bounds from bounded log error | The actual Green/reference error bound is not proved by the finite graph calculation. |
| CollarIntegrals | Exact exponential interval integrals, including 3/2 and 3/4 constants; bounds for actual complex coefficients and nonconstant actual comparison metrics; fixed-cutoff bounds | Integrability, coefficient bounds and pointwise actual metric comparison. Neither the actual metric nor coefficients are set equal to the model. |
| BranchDivisibility | Whole-branch vanishing kills all constant coefficients; constructs the shifted-series quotient; proves a common uniform bound and feeds it into collar integration; node-only vanishing counterexample | Uniform coefficient-series representation of an actual jointly holomorphic family. Vertical analytic factorization is proved pointwise and does not assert joint analyticity. |
| PatchVanishing | Actual analytic germs vanish after exp(cL) scaling whenever c is smaller than parameter decay; the two separating cross-patch limits | Analytic germs and parameter path; arbitrary complex phases are allowed. |
| GramBounds | PSD diagonal energies give a form upper bound through trace; actual eigenvalues give determinant sandwich; positive patch limits give form lower bounds; exponential Gram determinant/log bounds | Geometric patch independence and metric domination. Two-sided bounds suffice; no normalized target Gram limit is assumed. |
| PatchBounds | Integral patch Gram and normalization adapters for the matrix bounds | Finite patch measures, actual measurable coefficients, domination, central independence and full-Gram domination. See exact theorem statements for each condition. |
| SourceExpansion | Source log-norm expansion from the actual 99/45/45 graded Gram and a normalized limit with positive real determinant | The geometric full source Gram producer remains open. |
| LocalBudget | General bounded-remainder algebra; slope limits; positive/negative divergence; exact psi/direct-budget consistency | Source and target expansions when used directly. These are real-function consumers, not definitions of arithmetic degrees. |
| MetricBridge | Target log expansion from actual bounded patch sections, central independence, metric domination and diagonal energies; connected source/target matrix theorem giving budget divergence | The geometric identification of the matrices and low-level metric estimates. |

## Generalization

The graph solution works for arbitrary masses a+b=1, with positive edge length for its energy interpretation; algebraic uniqueness does not require positive masses. Exponential integral formulas allow general positive decay rates. Whole-branch series division allows any branch-parameter type and common coefficient bounds. Analytic vanishing allows any filter/path and complex phase with an explicit exponential decay gap. Gram bounds and exponential frame determinants work in any finite rank with arbitrary rates.

These general statements do not assert that arbitrary component genera have the same adapted frame dimensions or geometric asymptotics. In an unequal-genus two-component calculation, the heavier residual-norm component is the one with smaller genus; reversing the component labels changes the convenient block order. The concrete genus-three target rates are 4/9 twice and 1/9 four times. Their sum 4/3 and squared determinant exponent 8/3 are computed from the actual scaling matrix.

## Metric convention and collaboration

The target density is |f|^2 h dxdy for q=f dz^2, with h=norm(dz)^2. It is not |f|^2 h^2 dxdy. Source one-form density is conformally invariant with the corresponding residual area. Normalizing residual area to mass one changes the Gram by the reciprocal mass; its determinant correction can vary with the parameter. Canonical/Bergman probability volume need not differ merely by a scalar. Quillen norms include spectral corrections.

The other thread owns `PrymTorsionBudget` and the full 63-root torsion/RR ledger. We communicated this metric convention and kept its source/target comparison corrections explicit. The local B_infty result here does not replace its all-place arithmetic comparison or the independent lower estimate for the appropriate partition-function ratio. The final push contains only independently validated source and scope reports from both threads.

## Remaining foundational producers

1. Actual curve/plumbing construction, relative dualizing cohomology and base change, adapted section frames and geometric root correspondences.
2. A self-contained actual Green/reference comparison with a bounded error on thick parts and the entire annulus. The graph model alone cannot prove it.
3. A jointly holomorphic family producing the uniform coefficient series, patch bounds and actual metric integral model; the whole-branch series division proof is ready to consume that data.
4. Positivity/independence of the actual central component restrictions, and identification of the full 189-dimensional source Hodge Gram with the graded matrix model.
5. Integral finite-place extensions, all-place comparisons and precise target/source metric corrections for torsion/RR. No finite thickness is equated with complex L in this package.

The supplied note itself labels these dependencies as paper-level/external. The package preserves that boundary. There is no theorem claiming all genus-three stable curves have been handled.

## Validation

The umbrella and exhaustive named-declaration audit are `PrymArakelovSeparating.lean` and `PrymArakelovSeparating/Audit.lean`. The validation JSON records exact declaration counts, build/audit receipts, source gates and artifact hashes. Only propext, Classical.choice and Quot.sound are permitted in receipts. Static scans supplement Lean kernel checking and semantic scope review.
