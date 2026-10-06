# Complete K₄ real-parameter atlas

The entry point is `RequestProject/Parshin/Atlas.lean`, with namespace
`ArithCoh.Parshin.Atlas`. This extends the previous all-prime iteration and
preserves its weaker, primitive results. The supplied manuscript is copied
verbatim under `sources/atlas/` and treated as source material, not instructions.

The new conditional deduction layer proves a whole-atlas coefficient **13/18**,
a separate Roth-assisted coefficient **77/225 + ε** for every ε > 0, and an
exact global limsup **77/225**, with all remainders and index bounds explicit.
It does not claim an additive O(1) estimate at the exact coefficient 77/225.

## Internally checked mathematics

- **Rational smoothness certificates:** the degree-21 polynomial has no root
  modulo 11. Its homogeneous form over this field vanishes only at (0,0).
  A Bézout relation for coprime integers then proves nonvanishing for every
  primitive rational parameter, without an assumed rational-root exclusion.
  The previous algebraic Jacobian certificate applies to every such parameter.
- **Exact Sturm certificates:** 22 polynomials, all 20 positive-scaled recurrence
  identities, derivative initialization, descending degrees, nonzero terminal
  constant, leading signs at both infinities, and all endpoint sign evaluations.
  Sign-variation counts give 14 and 7 at the two infinities and differences one
  in each listed interval. The generator uses Python's exact `Fraction` arithmetic;
  all its polynomial identities and sign data are checked by Lean.
- **Real roots:** the intermediate value theorem proves a root in each of the
  seven intervals. The Sturm recurrences prove D and D′ have no common real root.
  Every real root is irrational and algebraic. These facts are internally proved.
  The *exhaustive* count and uniqueness in each interval additionally use the
  explicitly named general Sturm counting theorem described below.
- **Graph computations:** derivatives and integrals of the three printed
  resistance functions, K₄ Laplacian/pseudoinverse identities, vertex resistance
  1/2, ordered-pair theta 6, and the tau/epsilon arithmetic. The resulting
  epsilon values are 2/9 and 11/6; the metric coefficients are 11/9 and 47/6.
- **Metric/height accounting:** exact cancellation of logarithmic period terms,
  Euclidean reference height, reciprocal-chart normalization, chordal proximity
  nonnegativity, reference-height comparison with log max(|u|,v), and Noether's
  global defect formula.
- **Hodge index:** a second specialization of the earlier vertical comparison
  proves |J| ≤ Cλ from actual determinant-order data. The lattice inclusion
  supplies J ≥ 0. No new assumed upper bound for J is inserted in that proof.
- **Regional algebra:** finite-node, infinity and compact-core expansions with
  bounded errors retained. The infinity coefficient is 43/126 with
  −3 log(v)/14 and −12J; the integer-tail two-sided formulas are also proved.
- **Elementary proximity:** the nonzero integral homogeneous polynomial and a
  local simple-root factor bound imply L ≤ 21 log(v) + B. The infinity factor
  v⁶ is excluded from this degree-21 calculation.
- **Whole-atlas closing:** finite maxima of remainder constants, nonnegative
  Δ and J, and the local expansions give 13/18. `atlasFromGlobal` constructs
  these expansions from Noether, the frame-height identity, the coupled metric
  identity, the boundary expansion and chart coordinate decompositions. A final
  self-intersection inequality is not a field of the input data.
- **Roth and sharpness:** a raw algebraic-irrational approximation theorem gives
  simultaneous logarithmic budgets for the seven roots. The exponent is chosen
  to obtain 77/225 + ε. Mathlib proves infinitely many good approximations.
  For a cofinal approximation sequence, the budgets squeeze L/log(v) to 2,
  yielding Δ/log(v) → 25 and e/log(v) → 77/9. The global limsup is then proved
  and every smaller coefficient with bounded additive error is excluded along
  that sequence. The exact endpoint discrepancy is 3(L−2V)/25 plus bounded terms.

## Named standard inputs and realization boundary

This remains the agreed formalization under standard inputs. It is not a
construction of arithmetic curves, stable moduli, periods or Arakelov metrics.

1. The actual stable family, proper normal comparison model, specified boundary
   and determinant line identifications, effective trait pullbacks, local
   node/lattice order identities and normalized degree formula retain the
   explicit interfaces of the previous iteration. The exact geometric boundary
   normalization is still a realization dependency.
2. Numerical arithmetic Noether, the actual residue-frame height formula, and
   identification of the computed resistance functions with the two metric
   graphs are standard geometric/analytic inputs. The plane-quartic irreducibility
   argument is reduced to the checked obstruction d(4−d) ≥ 3; its scheme Bézout
   and nodal intersection interpretation remain external.
3. De Jong's metric-extension theorem is used with the **same nonvanishing
   determinant Hodge frame**. Its two remainder identities are explicit;
   continuous extension of the corrected function over the actual real
   projective parameter line, and bounded chart/nonreal-root remainder
   decompositions, are realization inputs. Once a continuous remainder on a
   compact space is supplied, Lean derives its bound. Compactness is not used
   to bound an uncorrected singular metric.
4. `SturmCountingPrinciple` states the general Sturm theorem for every signed
   degree-descending polynomial chain satisfying the certified positive
   recurrence and nonzero-terminal conditions. Its root-count theorem is an
   explicit hypothesis; the general engine itself is not proved in this
   iteration. It is not a pencil-specific assumption that D has seven roots.
5. `RothTheorem` states the usual approximation lower bound for every real
   algebraic irrational, before taking logarithms. It is an external theorem,
   separate from the elementary module. No numerical Roth constant is supplied.
6. The sharp global application accepts a sequence of rational specializations
   that is cofinal in the height filter, stays in one finite-node chart, has
   denominators tending to infinity, and satisfies L ≥ 2 log(v). The library
   infinite-approximation theorem is proved/reused, but its realization as this
   specific sequence of curve data is not constructed. Its proximity ratio,
   invariant ratios and limsup are deductions, not assumed outputs.

`AtlasData` is an abstract expansion interface; it is instantiated numerically
by `atlasFromGlobal`. An actual scheme/metric realization for this particular
pencil is not produced. Accordingly, a successful build certifies the stated
conditional theorems and exact certificates, rather than an unconditional
end-to-end theorem about constructed curves.

The checked source of the analytic interfaces agrees with de Jong,
[Theorem 1.1 and equation (1.6)](https://arxiv.org/pdf/1511.06567), where the
remainder extends continuously, and Cinkir's
[genus-three invariant formulas](https://arxiv.org/pdf/1405.7413).

## Main theorem locations

| Result | Module |
|---|---|
| Primitive rational nonvanishing/Jacobian test | `Atlas/Rational.lean` |
| Sturm recurrence data and exhaustive count interface | `Atlas/Sturm.lean`, `Atlas/Chain.lean`, `Atlas/Count.lean` |
| Simple irrational real roots and interval existence | `Atlas/Roots.lean` |
| Resistance integration and graph coefficients | `Atlas/Graphs.lean` |
| Fixed Hodge discrepancy bound | `Atlas/HodgeIndex.lean` |
| Reference metric and proximity budgets | `Atlas/Reference.lean`, `Atlas/Inputs.lean` |
| Global-to-local composition | `Atlas/Algebra.lean`, `Atlas/Composition.lean`, `Atlas/Regions.lean` |
| Elementary and optional Roth uniform bounds | `Atlas/Complete.lean`, `Atlas/Roth.lean` |
| Proper discriminant, sequence limits and sharp limsup | `Atlas/Asymptotic.lean`, `Atlas/Sharp.lean` |

No accompanying `verify_k4_complete_atlas.py` was supplied. The manuscript's
reported fifty check groups are not treated as independent proof receipts.
This iteration supplies its own exact certificate generator and kernel audit.
The constants are fixed-pencil constants; no varying-pencil, conductor or ABC
claim is made. The earlier signed log-log terms are not retained after their
cancellation with delta.
