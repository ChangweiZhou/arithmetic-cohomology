# Curated 2026 arithmetic-cohomology research archive

**Scope:** 26 selected original internal documents/scripts recovered from the project's prior research Library and deposited on `main` on 1 November 2026. This is a **historical source archive**, not an import of proved theorems into Lean, and is not a full export of the Library.

**Reading order:** start with the current [consolidated manuscript](../../../zhou_arithmetic_cohomology.tex), the [current proof code](../../../RequestProject/), and relevant [Parshin branch notes](https://github.com/ChangweiZhou/arithmetic-cohomology/tree/codex/parshin-branch/docs/Parshin); use these older texts for concrete calculations, counterexamples, historical reductions and precisely identified missing arrows. Archive claims are source-level research statements: many are superseded or conditional and have not been kernel-checked.

## Why these were selected

The original working Library contained hundreds of successive versions, often with duplicated source, conjectural implications later withdrawn, and external primary papers. We selected documents that (a) isolate a specific reusable construction or computation, (b) provide an explicit hostile/no-go test, (c) correct a numerical convention, or (d) record a historical critical-path boundary. We did **not** mass-upload third-party PDFs, raw temporary drafts, or every incremental agent transcript. Source TeX/Markdown is preserved as text, with line-ending normalization only; no mathematical claims have been silently corrected.

**Status legend:** 'historical' means preserved for context; 'negative audit' means the *archived text* identifies a failure, not that every claim was independently rechecked in this export; 'exploratory' is not a theorem; 'regression' is executable evidence, never a geometric proof.

## Foundations, duality, and no-go tests

| Source | Why preserve it | Interpretation |
| --- | --- | --- |
| [`arithmetic_cohomology_serre_parshin_v32.tex`](./foundations/arithmetic_cohomology_serre_parshin_v32.tex) | Polarized Serre–Parshin lifting, strict supported duality, and theta extension-defect gate | Historical comparison / gates |
| [`arithmetic_cohomology_borisov_parshin_v33.tex`](./foundations/arithmetic_cohomology_borisov_parshin_v33.tex) | Borisov quotient-Gaussian weight and correction to the naive Bost defect analogy | Historical comparison |
| [`arithmetic_cohomology_parshin_betti_v64.tex`](./foundations/arithmetic_cohomology_parshin_betti_v64.tex) | Betti compact support versus coherent/thermal arithmetic cohomology: explicit type mismatch | Counterexample or hostile audit |
| [`arithmetic_cohomology_iterated_heat_v67.tex`](./foundations/arithmetic_cohomology_iterated_heat_v67.tex) | Two-term perfect pushforward, arithmetic Leray, harmonic/Poisson and determinant bookkeeping | Historical foundations |
| [`arithmetic_cohomology_intrinsic_extension_audit_v69.tex`](./foundations/arithmetic_cohomology_intrinsic_extension_audit_v69.tex) | Middle extension/metric dependence and admissible polarization audit | Counterexample or hostile audit |
| [`arithmetic_cohomology_descent_nogo_v70.tex`](./foundations/arithmetic_cohomology_descent_nogo_v70.tex) | Counterexample to descent of the shape-sensitive middle scalar from derived/determinant data | Counterexample or hostile audit |
| [`arithmetic_cohomology_parshin_transfer_gap_v81.tex`](./foundations/arithmetic_cohomology_parshin_transfer_gap_v81.tex) | Genus-two transfer failure and genus-three target correction | Counterexample or hostile audit |
| [`arithmetic_cohomology_soule_sign_and_extension_audit_v98.tex`](./foundations/arithmetic_cohomology_soule_sign_and_extension_audit_v98.tex) | Gillet–Soulé/Soulé sign ledger and corrected supremum-versus-sum normalization | Erratum / retired route |
| [`arithmetic_cohomology_node_no_go_and_prismatic_frontier_v101.tex`](./foundations/arithmetic_cohomology_node_no_go_and_prismatic_frontier_v101.tex) | Obstruction to extending naive arithmetic p-jets over semistable nodes; prismatic alternative is exploratory | Counterexample or hostile audit |

## Tan–Miyaoka / arithmetic BMY investigations

| Source | Why preserve it | Interpretation |
| --- | --- | --- |
| [`tan_soule_arithmetic_bmy_consolidated_20260911.tex`](./tan_miyaoka/tan_soule_arithmetic_bmy_consolidated_20260911.tex) | Tan's geometric coefficient-three input versus arithmetic global positivity | Conditional research |
| [`tan_soule_full_merge_reaudit_20260911.tex`](./tan_miyaoka/tan_soule_full_merge_reaudit_20260911.tex) | Dependency audit of Tan/Soulé/Kodaira–Spencer/codifferent paths; locked bottleneck | Historical comparison / gates |
| [`tan_soule_miyaoka_exact_kernel_v6_20260911.tex`](./tan_miyaoka/tan_soule_miyaoka_exact_kernel_v6_20260911.tex) | Exact projective-bundle cubic and symmetric differential kernel | Local derivation / check |
| [`tan_soule_miyaoka_section_theorem_v7_20260911.tex`](./tan_miyaoka/tan_soule_miyaoka_section_theorem_v7_20260911.tex) | Attempted quantitative section exclusion; no global arithmetic sign established | Exploratory, not proved |
| [`tan_soule_log_cotangent_iteration_20260911.tex`](./tan_miyaoka/tan_soule_log_cotangent_iteration_20260911.tex) | Logarithmic cotangent and characteristic-class compatibility problem | Conditional research |
| [`tan_soule_direct_tan_determinant_audit_v15_20260911.tex`](./tan_miyaoka/tan_soule_direct_tan_determinant_audit_v15_20260911.tex) | Determinant-level audit, not a proof of Miyaoka positivity | Counterexample or hostile audit |
| [`tan_soule_master_nonregression_v12_20260911.tex`](./tan_miyaoka/tan_soule_master_nonregression_v12_20260911.tex) | Boundary/localization theorem statements and non-regression checks | Historical comparison / gates |

## Parshin, genus-three Frey and reproducible local tests

| Source | Why preserve it | Interpretation |
| --- | --- | --- |
| [`wilms_moret_bailly_genus3_scalar_audit_2026-08-11.tex`](./parshin/wilms_moret_bailly_genus3_scalar_audit_2026-08-11.tex) | Hyperelliptic/interior-divisor obstruction to scalar-only BMY arguments | Counterexample or hostile audit |
| [`20-quartic-determinant-and-modified-step8-rerun-2026-08-08.tex`](./parshin/20-quartic-determinant-and-modified-step8-rerun-2026-08-08.tex) | Quartic determinant normalization and modified Step-8 regression | Local derivation / check |
| [`23-arithmetic-kodaira-spencer-conductor-cohomology-restart-2026-08-08.tex`](./parshin/23-arithmetic-kodaira-spencer-conductor-cohomology-restart-2026-08-08.tex) | Arithmetic Kodaira–Spencer/conductor hypothesis audit and local reduction | Historical comparison / gates |
| [`handoff_2026-10-08_XXII.md`](./parshin/handoff_2026-10-08_XXII.md) | Klein quartic and coordinate-gauge no-go, including model index and Hodge-frame corrections | Counterexample or hostile audit |
| [`quartic_determinant_modified_step8_checks.py`](./parshin/quartic_determinant_modified_step8_checks.py) | Original exact arithmetic regression script for quartic normalization | Executable regression |
| [`arithmetic_kodaira_spencer_conductor_checks.py`](./parshin/arithmetic_kodaira_spencer_conductor_checks.py) | Original exact arithmetic regression script for KS/conductor calculations | Executable regression |
| [`parshin_stress_test_protocol_20261009.tex`](./parshin/parshin_stress_test_protocol_20261009.tex) | Parshin candidate adversarial test protocol and acceptance gates | Test protocol |

## Faltings modular-degree barriers and autopsies

| Source | Why preserve it | Interpretation |
| --- | --- | --- |
| [`direct_faltings_finite_In_autopsy_2026-08-11.tex`](./faltings/direct_faltings_finite_In_autopsy_2026-08-11.tex) | Finite-place I_n geometric/autopsy input and positivity-budget audit | Counterexample or hostile audit |
| [`modular_degree_two_wall_merge_audit_2026-08-09.tex`](./faltings/modular_degree_two_wall_merge_audit_2026-08-09.tex) | Upper/lower modular-degree wall reconciliation and audit | Counterexample or hostile audit |

## Two-dimensional Tate

| Source | Why preserve it | Interpretation |
| --- | --- | --- |
| [`two_dimensional_tate_thesis_pruned_audit_2026-09-01.tex`](./two_dimensional_tate/two_dimensional_tate_thesis_pruned_audit_2026-09-01.tex) | Early 2D Tate construction: pruned theorem claims, partial core and stopping criteria | Counterexample or hostile audit |

## Cross-branch proof gates and lessons

**Parshin/Hodge–Betti:** Ordinary compact-support Betti dimension, coherent compact-polarity and theta mass are not interchangeable. The old Serre–Parshin comparison and the Borisov quotient-weight construction provide different numerical functions; any claimed bound must identify its actual coefficient object, trace/metric and comparison. See [v32](./foundations/arithmetic_cohomology_serre_parshin_v32.tex), [v33](./foundations/arithmetic_cohomology_borisov_parshin_v33.tex), [v64](./foundations/arithmetic_cohomology_parshin_betti_v64.tex) and the [newer native de Rham candidate](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-branch/docs/Parshin/NATIVE_DE_RHAM_CANDIDATE_AND_PARSHIN_ENDPOINT_TEST_2026-10-31.md).

**Soulé and successive minima:** The rank-two small-extension approach was retired as the primary arithmetic BMY route after norm/circularity and strict saving audits. v98 corrects a supremum-vs-all-embeddings normalization, but this does not remedy the critical estimate. Do not restart ordinary minima, determinant-only or local simple-pole proposals without a newly proved non-circular strict saving.

**Tan–Miyaoka:** The original geometric log/orbifold coefficient-three inequality, exact A-type local corrections and arithmetic Chern receipts are distinct. No archive manuscript proves an arithmetic global coefficient-three positivity inequality. The [current log-Chern type-gate note](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/codex/parshin-branch/docs/Parshin/MIYAOKA_TAN_LOG_CHERN_TYPE_GATE_2026-11-01.tex) explains why relative generic rank-one differentials, a split rank-two bundle or an unmodified jet bundle do not automatically supply the needed geometric carrier. Do not equate a numerical Noether ledger with a one-sided estimate.

**Genus-three discriminants:** Bare plane-quartic discriminants are not invariant under non-unimodular coordinate changes; integral frame corrections must be kept. A scalar modular certificate generally has an interior smooth-hyperelliptic vanishing locus. The unqualified target `W < 3 D_node` is rejected by the historical Klein-quartic reduction test (with the exact field/metric assumptions retained). Prefer actual model-invariant line comparisons and pass the smooth interior and bad-reduction stress tests.

**Faltings modular degree:** Numerical upper- and lower-wall programs and finite-place contributions do not create an automatic contradiction. The archived autopsies should be read as falsification/normalization guards; reuse active branch results rather than reimplementing old barriers. The current formalization work belongs to Faltings, DRR, Mumford and Jorgenson branches separately.

**2D Tate:** The thesis/pruned audit explicitly separates finite adelic/local calculations from full global spectral/trace results. The archive does **not** authorize importing Fesenko results or claiming a complete end-to-end theorem. The project's 'reprove external inputs' constraint remains in force.

**Formalization boundary:** A historical PDF/LaTeX lemma is not a Lean proof; check exact declaration types and current branch provenance. Distinguish source mathematical input, Lean kernel-checked theorem, fixed-numerical-instance verifier, and assumed external geometric theorem.

## Reproduction and integrity

The two scripts in [parshin/](./parshin/) were executed on 1 November 2026 with Python 3. The quartic determinant script returned `all exact quartic determinant / modified Step-8 checks passed`. The Kodaira–Spencer/conductor script returned eight named `PASS` tests. These checks do **not** validate general BMY/Parshin claims.

Original sources were fetched from the user's authorized research Library and placed under their original substantive filenames wherever unambiguous. Two identically named `RESEARCH_HANDOFF.md` files exist in the prior Library: **only iteration XXII** was fully readable and migrated, renamed `handoff_2026-10-08_XXII.md`. Scripts have descriptive archive filenames; their full original source text is retained. The scripts and the original TeX texts do not depend on the archive INDEX for execution. GitHub's committed blob SHA is the permanent repository source identity.

Some important original Library records could not be safely migrated in this pass because full text was unavailable to the content retrieval mechanism, including genus-three Frey v81/v82, the 23 September 2D Tate consolidated-final source, later Faltings upper-wall/full-rank sources, and the other October 8 handoff. **Do not infer these were uploaded from their mention here.** The repository already retains many later native documents and checks; consult the active branch, not a reconstructed copy of an unreadable archive.

## Machine-readable source inventory

[2026 source status manifest](./SOURCE_STATUS.json) records each of the 26 uploaded paths, original title when renamed, research role, and archive-level status.

This archive is intentionally limited to internally authored research. Third-party original papers and PDFs remain bibliographic references, not redistributed repository copies.
