# Separating-node iteration: verified scope

Source: `g3_separating_node_iteration_2026-10-07.md` supplied by the user. This package proves new algebraic and analytic steps. It does **not** construct the specified pointed curves, their plumbing, or the 63 actual Prym Hodge families in Lean. Consequently the entire geometric theorem in the note is not yet formalized end to end.

## New proofs

| Module | Proved object | Generality and remaining input |
|---|---|---|
| RootStrata | Explicit two-sided equivalence between nontrivial pairs and the three restriction strata; actual counts 3,15,45,63 | Any pointed finite sets. Identifying these labels with actual curve two-torsion is still geometric work. |
| Grades | Actual coordinate-space ranks; kernel ranks of surjective linear maps; scale determinants | Arbitrary grade dimensions and coordinate surjections over any division ring. The 99/45/45 source and 95/44/44 kernel are coordinate models, whose identification with the Hodge filtration is not proved here. |
| AnalyticVanishing | A vanishing analytic germ factors by its parameter; all real logarithmic weights times its value tend to zero; log L/L tends to zero | Arbitrary filters, arbitrary complex phases, any positive exponential decay rate. No O(t) or weighted limit hypothesis replaces analytic vanishing. |
| WeightedProducts | Actual rescaled multiplication matrix converges to its associated-graded matrix; central six-product coordinates give leading diagonal 1,1,1,1,a,1 and determinant a | Arbitrary rectangular ranks and real weights. Analytic entries and central filtration compatibility are inputs; the rescaled limit is proved. The six-product corollary proves compatibility from the explicit central matrix. Curve multiplication must still produce those coordinates. |
| BidiskSeries | Absolute summability, uniform geometric mode bounds and coefficientwise limits of regrouped diagonal series | Arbitrary coefficient arrays satisfying a Cauchy bound. A bounded jointly holomorphic bidisk germ producing that bound, and equality between its restriction and the Laurent series, are not constructed. |
| CollarProducer | The regular collar Gram integral converges from the raw double coefficient arrays, for both collar ends | Any finite number of sections. Neither coefficient limits nor a final regular Gram limit are assumed. This uses the previously proved Fourier/integral model. It is not an identification with a geometrically constructed plumbing differential. |
| SchurDeterminant | det G_E = det G_K det G_quot; the actual target projection cometric is the inverse Schur complement | Arbitrary kernel/target ranks. Invertibility hypotheses are explicit. These are actual block matrices, not independent determinant variables. |
| GramScaling | Actual graded Gram determinant scaling and its logarithmic determinant norm; kernel exponent follows from determinant factorization and source/quotient scaled limits | General grade dimensions and exponents. Source model has r^270 Gram determinant factor, kernel model r^264. With r=sqrt L these are L^135 and L^132. The kernel limit theorem does not assume a kernel limit; source/quotient limits remain inputs. |
| NormCorrection | Exact normalized tensor norm coefficient -9/14 and exact prescribed-metric discrepancy identity | The scalar specialization requires the displayed source/quotient norm expansions. No boundedness or sign of the discrepancy is asserted. |

## What the coefficients mean

There are 18 bounded blocks and 45 proposed toric blocks, each with three symmetric-square coordinates. The coordinate grade census is therefore

    source: (3*18+45,45,45) = (99,45,45), total 189.
    target: (4,1,1), total 6.
    kernel of surjective grade maps: (95,44,44), total 183.

Their determinant frame weights in r=sqrt L are respectively 135,3,132. Gram determinants have twice these weights. `graded_gram_log_norm` computes the corresponding norm exponent from the actual congruence matrix, rather than assuming the norm exponent. `separating_graded_packet_log_sqrt` computes the normalized expression directly from two actual graded Gram matrices, retaining their residual log determinants. The resulting coefficient is

    3/2 - (2/63)*(135/2) = -9/14.

`separating_prescribed_metric_identity` retains psi = log norm(F_prescribed) - log norm(F_quotient) exactly. This package supplies no estimate for psi and no arithmetic degree inequality. The log L term is sublinear in L only as a local analytic statement.

## Relation to the existing foundation

The package reuses the actual regular collar integrals, paired-energy dominated convergence and uniform geometric majorants in `PrymBoundaryAnalytic`, the central product matrix in `PrymM3`, and mathlib analytic factorization and Schur complement inversion. The existing symmetric-square quotient convention has mixed Gram entry ab/2; none of this changes it. Existing `delta1_metric_asymptotics` remains the conditional quotient determinant consumer after the full normalized source Gram and full packet multiplication are supplied.

## Unproved geometric and analytic producers

1. The pointed elliptic/genus-two curves in the note, nonhyperelliptic smoothing, relative dualizing cohomology, base change, and actual two-torsion restriction correspondence.
2. The 63 cover families, their descended Hodge lattices, section bases, and actual six multiplication products with a_beta nonzero.
3. Joint bidisk analytic extensions and their uniform Cauchy estimates, varying residue c(t)=c(0)+O(t), patch domination, and identification of the full geometric Hodge metric with the collar-plus-patch integral. `CollarProducer` establishes the regular collar step from raw arrays; it is not yet the complete 189-dimensional Hodge Gram producer.
4. An actual filtered-kernel identification and adapted frame for the geometric map. The surjective grade rank and Schur identities are ready to consume this construction.
5. The optional explicit four-block limiting quotient cometric in the note, including its 15,6,45 constants, is not proved in this package.
6. Prescribed target metric control, integral finite-place realizations, and global arithmetic comparison.

These are missing theorems, not axioms or structure fields asserting their desired conclusions. No genus-three stable-boundary theorem or general-genus geometric extension follows merely from the coordinate generalizations.

## Validation

The umbrella is `RequestProject/Parshin/PrymSeparating.lean`; `PrymSeparating/Audit.lean` prints axioms for every named authored definition, abbreviation and theorem. Exact counts, source hashes, build status and fresh axiom receipts are recorded in `PRYM_SEPARATING.validation.json`. `PRYM_SEPARATING.axioms.log` is generated by a fresh Lean invocation. The allowed logical axioms are only propext, Classical.choice and Quot.sound. The static source scan supplements, and does not replace, elaboration and axiom checking.
