# Parshin and Frey proof formalization

The [refined genus-three stress-test protocol](STRESS_TEST_REFINEMENT_2026-10-11.md)
targets full stable thickness with the field term retained. It replaces the
zero-yield least-lift emphasis with contact at three prime sets, smooth-pole
charts, inverse weighted-cusp construction, and near-critical admission bands.
This is a design for future execution; existing cusp results are linked separately.

The supplied iterations XXXVI and XXXVII are formalized in
`RequestProject.Parshin.IterationThirtySix` and `IterationThirtySeven`.
The [source-to-theorem report](ITERATIONS_36_37_2026-10-09.txt) distinguishes
actual local-ring, polynomial and prime-valuation proofs from numerical
deductions with explicit geometric inputs. All 115 declarations in nine
producer modules passed the exhaustive private-import kernel audit.
Stable-model, Prym, dyadic and arithmetic-discriminant realization remains
open; no global Mumford, Noether or Parshin theorem is claimed.

This directory accompanies `RequestProject.Parshin` on `codex/parshin-bmy`, based on the published Sparkie checkpoint `b2bf2ef0cf9713f88bcd861da59aa004baee89a3`.

The scope follows the user's revised instruction of 2026-10-04: assume standard inputs and formalize the proofs first; defer end-to-end formalization. All numerical conclusions below are conditional Lean theorems. The numerical variables are not yet defined as invariants of a Lean arithmetic-surface object. External inputs are theorem arguments or data fields, never new Lean axioms. The files add no `sorry`, `admit`, or postulated theorem. `autoImplicit` is disabled throughout this development.

The local 2026-10-05 ramification iteration is documented separately in
[RAMIFICATION.md](RAMIFICATION.md), including the manuscript-specific bridges
that remain unproved. Its validation record is separate from the earlier work.

## Development order

1. `Parshin_BMY_multipoint_iteration_20261004.tex`: multipoint comparison, Belyi corollary, subcritical absorption, and hyperelliptic regressions.
2. `Frey_genus3_multipoint_BMY_20261004.tex`: the original two-fibre evaluation and coefficient **23**.
3. `Frey_BMY_refinement_v2.tex`: exact cokernel accounting, four-model intersection, adaptive evaluation, coefficient **5**, then the skeletal refinement to coefficient **2**.

The primitive comparison and coefficient-23 proofs were checked before the refinement modules were developed. The branch keeps them as separate modules and commits. The zip's TeX matches the copied refinement source byte for byte; its Python script was inspected as source material and was not treated as a proof or an instruction to execute. Original sources are preserved under `sources/`; `SOURCE_HASHES.json` records their hashes.

## Exact conclusions

The general comparison proves

`e ≤ 12 E − Δ − δ + 4g log 2 − 2g log π`.

The Belyi height and signed-sum bounds have the source's exact polynomial coefficients, and the absorption theorem divides only after proving `1 − 12β > 0`.

For the original Frey calculation:

- `h ≤ 2 log c + (29/4 log 2 + 3/2 log 3 − 3/2 log π)`;
- `e + Δ + δ ≤ 24 log c + (99 log 2 + 18 log 3 − 6 log π)`;
- `e ≤ 23 Δ − δ + (123 log 2 + 18 log 3 − 6 log π)`.

For the refinement:

- `h ≤ 1/2 log c + (13/2 log 2 + 2 log 3 − log 5 − 3/2 log π)`;
- `e + Δ + δ ≤ 6 log c + (90 log 2 + 24 log 3 − 12 log 5 − 6 log π)`;
- the odd-prime budget first gives coefficient 5 with constant `96 log 2 + 24 log 3 − 12 log 5 − 6 log π`;
- the skeletal argument gives `Δ ≥ log(abc) − 4 log 2`;
- consequently `e ≤ 2 Δ − δ + (105 log 2 + 24 log 3 − 12 log 5 − 6 log π)`.

The signed and absolute-delta variants are separate theorems. All constants are exact real logarithms; the papers' rounded decimal display values are not used or certified. No general BMY theorem or Fermat-exponent bound is asserted.

## Standard inputs and interfaces

The following are deliberately external to the present geometric realization:

| Input | Lean interface and use |
| --- | --- |
| Numerical arithmetic Noether in the specified metric convention | `noether` is a predicate; every use carries an explicit `hN`/`hNoether` argument. |
| Arithmetic adjunction and Hodge index | `point_gap` receives the intersection expansion and nonpositivity, then proves the exact gap and inequality. |
| Canonical divisor degree and evaluation identification | `evaluation_separates_of_zero_bound` receives the standard zero-count bound; `select_evaluation_basis` proves the selection using finite-dimensional duality. |
| Integral evaluation, determinant/Smith length, and Hodge arithmetic degree | `metric_cancellation`, `local_cokernel_identity`, `global_cokernel_identity`, and the degree fields in `AdaptiveHeightData`. No extra cokernel discount is assumed. |
| Polar coordinates and restriction of the global Hodge integral to a disk | `disk_evaluation_global` takes the comparison of concrete radial energy with the global squared norm. The circular and radial mean-square inequalities themselves are proved from Mathlib's Cauchy formula. `disk_evaluation_open_limit` proves the boundary-radius passage. |
| Hadamard and the identification of Gram/evaluation matrices | The `hHadamard`/`hadamard` inequalities in the final interfaces. Root substitutions, row-norm reasoning, uniform bounds, and cancellations are proved. |
| Standard Taylor-coefficient/Bessel row bound | `jet_comparison` receives the row log bound and Hadamard, and proves the exact factorial constant. |
| Belyi model existence, Riemann–Hurwitz and the published finite-place estimate | `belyi_degree` and `belyi_from_standard_inputs`. The finite bound is the stated external input of the first paper, not a claim that it has been derived from the existing repo. |
| Plane-quartic adjunction, birational duality trace, and residual ideal inclusion | Coordinate-lattice and norm data in `AdaptiveHeightData`. `four_model_intersection`, coordinate uniqueness, its determinant, model equations, and root-product norm are proved independently. |
| Hensel unit roots and interpretation of the odd-prime stable charts | `FreyNodes` proves the displayed equations, distinct branches, and thickness addition. Identification of those charts on the stable model, component smoothness, and their global node contribution remain geometric input; `original_frey_results` exposes this in `hoddNodes`. |
| Weierstrass invariant definitions and valuation rules | The invariant polynomial identities and residue-field numerator units are proved. `elliptic_j_valuation` applies the standard valuation formula; `discriminant_from_skeleta` receives its per-prime realization explicitly. |
| ABBR compatible skeleta and harmonicity, Tate circle length, graph stabilization, and node-length interpretation | `CircleCoverData` stores degree/length rules, zero divergence, concrete bridge cuts, mapped-edge accounting, and the standard cycle-core sublength. It contains no circle-bound field. `CircleCoverData.bound` proves bridge exclusion and the inverse-slope sum, then `discriminant_from_skeleta` proves the local and global losses. |
| Prime-factorization log identity and normalized node sum | `hfactorization` and `hstable` in `discriminant_from_skeleta`. The actual natural-integer odd-part size estimate is proved in `FreyOddPart`. |

Mathlib's product formula, number-field norms, quotient cardinalities, and fractional-ideal operations are used to prove `MetrizedFractionalLine.degree_eq_section`, principal quotient accounting, tensor degree and invariance under a change of coordinate. These are actual number-field theorems, not extra input axioms.

The remaining end-to-end work is to construct arithmetic curves/models and their Hodge metrics in Lean and instantiate these interfaces with those objects. In particular, compiled numerical deductions do not discharge those geometric input obligations.

## Source-to-theorem map

All theorem names below are in `ArithCoh.Parshin`.

| Source result | Lean proof |
| --- | --- |
| First paper §2 exact Hodge-index gap | `point_gap` |
| §3 selecting g evaluations from more than 2g−2 points | `evaluation_separates_of_zero_bound`, `select_evaluation_basis` |
| §3 scalar/index invariance | `principal_quotient_log`, `MetrizedFractionalLine.reframe_degree` |
| §4 disk L² bound and row bound | `holomorphic_radial_evaluation`, `disk_evaluation_global`, `disk_evaluation_open_limit`, `evaluation_row_norm` |
| §4 metric cancellation; §5 witness-cost BMY | `metric_cancellation`, `multipoint_bmy` |
| §5 Belyi fibre size and height/sum bounds | `belyi_degree`, `belyi_from_standard_inputs`, `belyi_coarse` |
| §6 strict absorption, including positive part | `absorb_numerator`, `absorb`, `critical_coefficient` |
| §7 Vandermonde and local valuation cancellation | `hyperellipticEvaluation_det`, `hyperellipticTwo_det`, `hyperellipticThree_det`, `local_vandermonde_cancellation` |
| Appendix jet determinant constant | `sum_log_factorial`, `sum_jet_weights`, `jet_comparison` |
| Original Frey §2 same-fibre obstruction | `same_fibre_det_zero` |
| §3 normalization and determinant scaling | `frey_normalization`, `freyCoordinateMatrix_det` |
| §4 actual points/determinant and analytic maximum | `primitive_point_values`, `primitive_evaluation_det`, `primitive_arch_from_evaluation`, `primitive_arch_uniform` |
| §5 finite degree and §6 height/sum | `original_finite_from_norms`, `primitive_height`, `primitive_sum`, `original_frey_results` |
| §7 odd charts, thickness and odd-part size | `frey_node_chart`, `frey_node_uniformizers`, `two_node_branches_distinct`, `two_node_thickness`, `frey_odd_part_size` |
| §7 coefficient 23 and absolute variant | `primitive_bmy`, `primitive_bmy_absolute` |
| Refinement §2 exact cokernel identity | `local_cokernel_identity`, `global_cokernel_identity` |
| §3 four model equations and intersection basis | `model_a`, `model_b`, `model_c`, `four_model_intersection`, `intersection_coordinates_unique`, `intersectionMatrix_det` |
| §3 finite-degree saving | `root_product_norm`, `refined_finite_from_norms` |
| §4 adaptive determinant and norm | `adaptive_point_values`, `adaptive_evaluation_det`, `adaptive_arch_from_evaluation` |
| §4 maximum, cancellation and height | `adaptiveQ_hasDerivAt`, `adaptiveQ_derivative_pos`, `adaptiveQ_uniform`, `refined_height`, `AdaptiveHeightData.bound` |
| §4 sum and separate coefficient 5 | `refined_sum`, `intermediate_bmy` |
| §5 harmonic cut and finite-cover circle argument | `sum_divergence_eq_cut`, `bridge_flow_zero`, `inverse_slope_length`, `CircleCoverData.bound` |
| §5 quotient/invariants/unit numerator/j valuation | `elliptic_quotient`, `elliptic_c4`, `elliptic_equation_discriminant`, `elliptic_j`, `elliptic_numerator_unit`, `elliptic_numerator_odd`, `elliptic_j_valuation` |
| §5 discriminant, including the exact min(m,4) loss | `discriminant_loss`, `discriminant_from_skeleta` |
| §6 positive-integer estimate and coefficient 2 | `product_size`, `log_c_discriminant`, `refined_bmy`, `refined_bmy_absolute`, `refined_frey_from_inputs` |
| §7 hypothetical Fermat and Gate-0 substitutions | `fermat_height`, `fermat_discriminant`, `fermat_gate` |

## Verification

Run `lake build` from the repository root. `RequestProject.Parshin.Audit` prints the kernel axiom dependencies of every added theorem; `AXIOMS.txt` preserves the checked output. `VALIDATION.md` records the final full-build result. The only allowed axiom dependencies for these theorems are Lean's `propext`, `Classical.choice` and `Quot.sound`.

The subsequent asymmetric K₄ pencil iteration is documented in
[K4_PENCIL.md](K4_PENCIL.md). It has its own source hashes, proof hashes,
validation record and complete theorem axiom audit. The previously paused
universal attempt remains outside the checkout.

The graph energy, quotient norm and complete-minor framework is documented
in [DETERMINANT_ENVELOPE.md](DETERMINANT_ENVELOPE.md), with public entry
`RequestProject.Parshin.Envelope` and a separate complete theorem audit.

The full raw cokernel, sharp unit-separated raw bound, and simultaneous
four-Prym packet theorem are documented in
[PRYM_MIXED_PACKET.md](PRYM_MIXED_PACKET.md).

The general-genus polynomial compression, raw discriminant bound,
four-block collision coverage, and arbitrary-rank stable frame law are
documented in [PRYM_UNIVERSAL.md](PRYM_UNIVERSAL.md), with public entry
`RequestProject.Parshin.PrymUniversal`.

The isolated triple-cluster stable frames, weighted minor law, complete
560-pair census, individual cyclic cokernels, and fixed-packet defect and
repair are documented in [PRYM_TRIPLE_CLUSTER.md](PRYM_TRIPLE_CLUSTER.md),
with public entry `RequestProject.Parshin.PrymTriple`.

The genus-three ordinary packet image, finite incidence certificates,
compact-type and one-node product calculations, and computational boundary
atlas are documented in [PRYM_M3.md](PRYM_M3.md), with public entry
`RequestProject.Parshin.PrymM3`. The report distinguishes Lean deductions
from geometric inputs and the computational graph classification.

The actual tripod-cover Poisson solution, resistance, ordered theta and
edge-integral tau computation are documented in
[PrymTripodGreen/FORMALIZATION.md](PrymTripodGreen/FORMALIZATION.md), with
entry `RequestProject.Parshin.PrymTripodGreen`. This proves the sharp
electrical defect bound for all positive tripod lengths and supplies a
conditional analytic consumer; the geometric and metric realizations remain
explicit obligations.
