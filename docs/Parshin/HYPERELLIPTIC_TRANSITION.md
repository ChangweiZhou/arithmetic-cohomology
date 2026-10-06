# Hyperelliptic transition iteration

This round formalizes the deductions in `hyperelliptic_transition_iteration.tex` on `codex/parshin-ramification`, after Horikawa commit `c4dfc4a`. It follows the agreed convention of using explicit standard geometric and metric inputs. It is not an end-to-end construction of Arakelov invariants of the displayed quartics.

The source manuscript is preserved verbatim in `sources/transition/`. The companion Python script and its claimed 83 check groups were not supplied in this request and are not verification evidence for this delivery.

## Certified conclusions and proof order

The public entry point is `RequestProject/Parshin/Transition.lean`, exported by `RequestProject/Parshin.lean`. The namespace is `ArithCoh.Parshin.Transition`.

1. **Arithmetic.** Define the actual integer forms `A = v² − 2u²`, `B = v² + 2u²`, `P = v⁴ − 4u⁴`. Prove `P = AB`, `A ≠ 0` for every nonzero integer `u` (even without primitivity), `|A| ≥ 1`, positivity and norm bounds for `B`, their logarithmic consequences, and the logarithmic height lower bound. The irrationality of √2 is an existing Mathlib theorem, not a supplied Diophantine approximation estimate.
2. **Geometry.** Prove the quadratic-cover reciprocal chart identities, actual quartic partial derivatives and affine second derivatives, the nodal Hessian and parameter derivative. Prove singular-point elimination and nodal nondegeneracy over any field in which 2 is nonzero. Prove Fermat gradient nonvanishing, the component-degree budget used in the two-node irreducibility argument, rational avoidance of the boundary polynomial, and discriminant homogenization. Scheme-theoretic interpretations are listed below.
3. **Finite.** Apply the existing normalized all-prime comparison to each specified divisor pair: `u`, `P²`, and `1`. Their logarithms are proved to be `log|u|`, `2(log|A| + log B)`, and zero. `two_only_cost` isolates discrepancies supported at two. `contact_and_properness` derives the coefficient-1/4 contact bound and `δ₀ ≥ 4 log max(|u|,v) − C₀`.
4. **Metric.** `metric_slope` starts with the separate delta/Hodge-frame coupling and modular section order, then cancels the Gram terms. It proves the slope `4h/3 + d₀/3 + 3d₁ − ε` and the exact remainder. Continuous input remainders give a continuous output remainder. The loop resistance integral is proved using the fundamental theorem of calculus; the graph coefficient arithmetic yields `ε = 4/9` and nodal slope `2/9`, using the standard graph formula. `corrected_continuity` glues local continuous remainders and regular chart corrections; compactness supplies a bound only for the corrected function. The chordal product and rational metric identities are proved algebraically with explicit nonvanishing conditions.
5. **Closing.** Preserve the intermediate formula with the Euclidean norm `Q = u²+v²`, before using `Q ≤ B ≤ 2Q`. Prove
   `e = (4/9) log|A| + (14/9) log B + bounded error`,
   with error budget
   `C₀/3 + 3C₁ + 4C_H/3 + C_R + (2/9)log 3 + (8/9)log 2`.
   The exact residual is `e − (7/9)Δ = −(10/9)log|A| + error`, so the coefficient-7/9 bound follows from integrality of `A`.
6. **Pell and asymptotics.** Implement the actual recurrence `(v,u) ↦ (3v+4u,2v+3u)` starting at `(1,1)`. Prove its norm is −1, its gcd is one, both coordinates are positive, `uₙ ≥ n+1`, and `Bₙ = 4uₙ²−1`. Prove bounded logarithmic offsets and divergence. `pell_endpoints` proves both ratios tend to 1/4 and 7/9. `no_smaller_coefficient` excludes smaller coefficients with any additive constant. `family_limsups` proves the literal limsups over all primitive pairs in the filter `comap parameterHeight atTop`, using proved Pell cofinality and uniform upper bounds.
7. **Results.** `PairData` records prime support, local orders, ramification, residue degrees, extension degree, the degree identity, nonnegative orders, and Cartier trait discrepancy bounds. Its arithmetic mass and budget are definitions. `pair_comparison` derives the normalized finite error; `pair_nonnegative` proves nonnegativity. `uniform_family` composes three such local comparisons with the corrected compact metric to obtain the global formula, contact inequality, self-intersection inequality, and properness estimate. No final contact or self-intersection inequality is a field of `PairData`.
8. **Subchart and valuations.** Prove the actual logarithmic shape factorization on a finite real subchart, extract bounded shape logs on a specified compact set avoiding zero and nodes, and derive the compact coefficients 1/8 and 1/2. Prove the primitive discriminant order at every odd prime and the same-frame presentation-index accounting. The latter uses the preceding round's exact Horikawa identity and retains any error at two.

## Standard realization inputs

The Lean theorem signatures expose inputs; they are not newly declared axioms. The following realization work remains deferred:

- Construct the weighted complete intersection and reciprocal chart as schemes, glue and prove properness/flatness, apply adjunction, cohomology/base change and Nakayama, and identify their canonical bases. Interpret the calculated gradients/Hessian as smoothness, ordinary nodes and first-order smoothing. Supply Bézout and the nodal component interpretation to conclude geometric irreducibility, connected normalization and the weighted dual graph.
- Identify the actual stable-stack divisor **pairs**, including sections, on the entire characteristic-zero covering base: hyperelliptic pair `2[0]`, nonseparating pair `2 Div(R⁸−4T⁸)`, separating pair zero. Equality only on the smooth open does not suffice.
- Construct the proper normal comparison model and lifted stable family. Supply the finitely supported vertical Cartier discrepancy, coefficient-effectivity criterion and positive trait pullback. The existing `AllPrime.vertical_domination` and `AllPrime.trait_bound` prove the subsequent domination. `PairData.trait_bound` is the interface for those previously proved deductions after the Cartier objects are realized. Uniform budgets come from one fixed model; arbitrary varying models would not justify a uniform constant. Characteristic two is included in prime support, not discarded.
- Identify each normalized mass with the curve's stable arithmetic invariant, and supply the intrinsic identity from the previous Horikawa round (ultimately integral modular/divisor orders, the degree of the actual section and numerical Noether).
- Supply the one-parameter delta/Hodge-frame metric inputs and modular norm realization. Identify the two-loop graph, apply the standard tau/epsilon relation, and identify the continuous local corrected remainders and their agreement with the chordal correction in each chart of the complete real projective line. `corrected_continuity` and compactness finish the analytic/topological deduction once these local chart data are supplied; the formal code does not itself construct a period map or a real projective moduli family. No globally bounded uncorrected `Φ` is assumed.
- Supply the discriminant's general resultant/Klein interpretation and its weight-27 scaling, already used in the preceding round. Polynomial homogenization and odd-prime orders are proved here. The new manuscript's alternative homogeneous resultant proof is not implemented as a general resultant construction.

These are fixed-family results. There is no assertion of a genus-three BMY inequality for all curves, a uniform bound when tangential moduli vary, a conductor bound, an ABC consequence, or effective numerical remainder constants.

## Primary metric sources checked

[De Jong, *Faltings delta-invariant and semistable degeneration*](https://arxiv.org/pdf/1511.06567), Theorem 1.1 and equation (1.6), supplies the delta and Hodge-frame asymptotics. Its definition of `∼` specifies continuous extension of the difference. This supports the local continuous remainder interface rather than only a ratio asymptotic.

[Cinkir, *Admissible invariants of genus 3 curves*](https://arxiv.org/pdf/1405.7413), Theorem 2.3, supplies the genus-three graph formula. The two unit-loop integral and coefficient substitutions are independently proved in Lean.

The integral modular input and Klein normalization are inherited from the [Horikawa scope report](HORIKAWA_DEFECT.md), with its primary references and audit.

## Verification

`Audit.lean` lists every new named theorem. The independent receipt gate permits only `propext`, `Classical.choice`, and `Quot.sound`, and checks for missing/unexpected receipts. `transition-validation.json` records the full Lake build, theorem audit, whole-project source scan and source hashes. `transition-axioms.log` preserves the fresh receipts. The source gate rejects proof shortcuts but is supplementary to kernel checking and semantic scope review.
