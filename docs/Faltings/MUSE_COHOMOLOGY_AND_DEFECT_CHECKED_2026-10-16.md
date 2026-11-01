# Checked Muse integration: cohomology transport and conditional defect bounds

2026-10-16. Based on Faltings parent `52c0466720e82cc9b0c19674b45d0676e1d11f4c` and [reviewed Muse commit 6d31183](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/6d31183ff29c18a0b27389517b6f6ff9ad9a2cfd). Scope: eight focused producer sources, three missing previously checked donor sources, and two audits totaling 49 printed declarations. No aggregate facade is changed.

## Cohomology transport

`DerivedTransport` gives all-degree additive and scalar-compatible transport for actual Ext-based sheaf cohomology along closed embeddings/immersions, including compatibility over a base. The concrete Faltings specialization constructs the full vertical-fibre inclusion as a closed immersion and gives its all-degree additive, linear and O_K-linear cohomology comparisons. It also proves finite presentation of the fibre line bundle's projective pushforward, under the explicit fibre-separatedness and finite-affine-cover line-bundle-atlas hypotheses.

These are full-fibre results. The actual original reduced component, its closed immersion and proper intrinsic-residue-field geometry already exist in the checked branch. The combined audit imports that existing component owner and the already-checked all-degree projective finite-module endpoint alongside the new transport and the normalization bridge. This verifies their coexistence; it does not construct a new original-component cohomology adapter or certify component finite H0/H1.

`FibreCohomologyFiniteness` still takes the field/action/reduction map, scalar compatibility, finite-dimensional H0/H1 and higher-degree vanishing as inputs. The later Muse residue-scalar module is not included in this packet. The remaining work includes attaching the literal original-component/base/residue-field actions and using the existing finiteness endpoint without dropping H1 or the intrinsic constants-field degree.

The 149-source combined-audit closure has 143 byte-identical parent sources. `DerivedAdjunction` is already identical and is retained. Only the three missing donor sources `PushforwardSectionsCore`, `SectionModuleCore` and `SheafActionSectionsCore` are added. The two producer adaptations preserve the Muse proof bodies and change imports only; the component source also adds the direct `Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas` owner import.

## Conditional defect bounds

The checked graph/algebraic slice preserves the corrected uniform quantifier order: a constant exists before all degeneration parameters `s` with `s_e >= 2`.

- From `Theorem7Data`: `delta(s) + 6*logDetY(s) >= graphPart(s) - C` uniformly in `s`.
- With `LogLogDominated` as well: `delta(s) >= graphPart(s) - (1/2)*sum(s_e) - C'` uniformly in `s`.

The graph-part homogeneity and the reduction of fibrewise delta identification to the supplied `rel_F` equality are also checked. `GraphGreenData`, `Theorem7Data`, `LogLogDominated`, and the required fibrewise metric relation remain explicit inputs. The stronger uncorrected uniform bound for `delta - graphPart` is not restored. This packet does not construct the analytic inputs, period-matrix estimates, or the Faltings metric comparison.

The six defect producers preserve the reviewed Muse non-import source lines. The existing two Deligne-constant files receive only explicit tactic imports; their existing definitions and proof bodies are unchanged. The separate determinant-metric preparation is not included.

## Verification and retained failure history

The two cohomology producers passed at 16:34 and 16:38 UTC; their combined audit passed at 16:42 UTC. Its 22 reports cover 19 declarations from the producer slice and three retained endpoints. The six defect producers and their 27-report audit passed by 16:43:55 UTC. All reported axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`; none contain `sorryAx`. The defect open-items data declaration has an empty axiom list.

Lean 4.28.0 and mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` were used. Exact source hashes, successful terminals, actual compiler-origin evidence, import-manifest hashes, accepted donor provenance and both audit outputs are bound in the [compact receipt](../../verification/faltings-muse-cohomology-defect-20261016/CHECKED_RECEIPT.json). The [cohomology audit output](../../verification/faltings-muse-cohomology-defect-20261016/MuseCohomologyCombinedAudit.log) and [defect audit output](../../verification/faltings-muse-cohomology-defect-20261016/MuseDefectGateAudit.log) are published verbatim.

The first component compilation failed because the `HeightOneSpectrum` declaration owner was not imported. Its exact failed source, log and partial setup artifact are preserved locally. Adding the direct owner import produced the accepted source. The following combined audit stopped before setup because an existing component owner was absent from the evidence binding. An audit-only successor added eleven already-accepted modules and 154 artifact pins; neither producer needed recompilation. The final audit then passed. These earlier failures remain recorded rather than being represented as successful runs.

The exact checked source bytes are preserved. The combined audit's obsolete `Prepared, not executed` comment is superseded by its successful execution. The component module's old prose claiming that individual component immersions are unavailable is superseded by the existing checked original-component construction; only its concrete specialization here is to the full fibre. References to broader historical imports in comments do not expand the actual checked import closure.

## Remaining boundary

Original-component cohomology/scalar attachment, proper-component finite H0/H1, cycle-length/residue-degree, native insertion/exact-row, Euler, geometric curve RR/adjunction/intersection, determinant metrics and analytic metric comparison remain open. The previously checked normalization bridge still assumes curve RR and adjunction. Arithmetic Riemann–Roch is not complete. These are focused source/audit acceptances, not a whole-branch build or CI acceptance.
