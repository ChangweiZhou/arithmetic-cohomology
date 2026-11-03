# DRR theorem-backward integration review

Reviewed against `bbbecfc00d9bfbe54e604fc53369eb1443863967` on October 13, 2026. This is an evidence correction and integration map, not whole-branch acceptance.

## Actual endpoint

`DRR/ArithmeticDRRIsometry.lean` targets the actual isometry from the twelfth power of the cohomological determinant with its Quillen metric to the Deligne-pairing expression with the pinned Faltings/Deligne metrics. Its current scalar assembly takes `MetrizedDRRInput` and the explicit `DeligneUniversalComparison`. A freely rescaled one-generator norm, supplied GAGA equivalences, or supplied Mumford dictionary does not construct the corresponding geometric input.

## Checked producers that must be reused

The following current source bytes exactly match successful published historical compiler receipts in `verification/focused-runs/receipts/`:

- `RequestProject.ProjectiveFiniteness.ArithmeticCurve.json`, October 2, 13:58:50 UTC: actual arithmetic H0/H1 finiteness from genuine local line frames. Source SHA256 `c694564d0f28e631eac4851191d04d4b851a2e54a553a24f7e83919df153b5a3`.
- `RequestProject.ProjectiveFiniteness.ProjectiveCohomology.json`, October 2, 13:55:24 UTC: finite cohomology of the actual finitely presented projective sheaf. Source SHA256 `f5ced19941b4254307fb1002ead234af802ec782e7e6a7af56661ba3785dac37`.
- `RequestProject.PNCohomology.PNMain.json`, October 2, 08:08:19 UTC: actual projective twist cohomology. Source SHA256 `487f0512bc1fac8a25ff523feefd04ea9abc86c8f0f6ccacadab2f6d20f14188`. Its current ordinary `PNCohomology/AxiomAudit.lean` also matches its historical receipt; the retained audit output reports only standard axioms.
- `RequestProject.TwistGeneration.FiniteTwistResolution.json`, October 2, 07:36:44 UTC: actual finite-twist partial resolutions. Source SHA256 `7cb8552046de71ae7ffe220e470c7b8b678e186467d4b7a10a8c196558cbf437`.
- `RequestProject.ProjectiveFiniteness.Regressions.json`, October 2, 14:06:14 UTC: the geometric arithmetic model and its H0/H1 comparisons without supplied cohomology finiteness. Its current source hash matches. This is a successful compilation receipt; its named empty-output log is not present at the reviewed branch path.
- `RequestProject.ProjectiveFiniteness.ArithmeticModel.json`: the current source exactly matches SHA256 `d7d679f7d0f60751d0668ec70a7fb8ef39dc3d1182e799ee90997ac23805f2ae` and its successful historical receipt. `projectiveCurveOKModel` and `projectiveCurve_OK_codifferentDuality_of_localFrames` already construct the actual model from geometry and local frames with both finiteness inputs discharged.
- `RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant.json`, October 5, 11:08:40 UTC: the independently rebuilt geometric Serre trace inverse agrees with the coherent integral determinant family on the chosen actual models. Source SHA256 `e16c7b8d73c66e99d1805c53ecd81d0357e9a781b5856571cbcc53d0453044b1`. The separate line-sheaf-changing comparison remains a distinct interface.

These are historically checked source results. Their current recursive artifact closures have not thereby been qualified: several dependency imports and compatibility facades have changed. Missing artifacts in the recovery workspace are not evidence of missing mathematical proofs. The recent narrow finite-resolution and global-coherence checks establish the current selected lineage and adapters; they should not be presented as the first proofs of abstract projective finiteness.

## Selected cross-branch attachment

Mumford has checked the intrinsic exterior comparison for the literal original immersion conormal, its generator-one normalization, and same-sheaf atlas coherence. The next concrete receiving interface is an isomorphism between the checked `Mumford.OriginalConormal.omegaAdj` and the original `RelativeCanonical.omegaAdj` used by DRR, with native H0 naturality. Both use the same immersion conormal and ambient canonical pullback, but their frame constructions must be compared by actual maps. This bridge is being prepared separately; it is not inferred from matching informal names.

The Jorgenson literal zeta derivative can remove Wentworth's jump-model special-value premise. That scalar connection does not identify the model with the physical jump determinant or prove the genus-one geometric anchor.

## Genuine remaining boundaries

- The Round 30 original geometric quotient maps, full Snake naturality, square-zero shear and integral inverse are source-written, uncompiled candidates. Their status is not upgraded by checks of generic finite-model or exact-row cores.
- The next D2 proof is determinant one for the actual square-zero shear on the finite-projective integral quotient, then attachment to both genuine supported rows and the exact graded/Koszul quotient-factor permutation. The resulting equality must reach both published `arithmeticTwoStageInsertion` maps. No global freeness, ambient H0 surjectivity, H1 vanishing, or vanishing of the connecting-image defect is assumed.
- Universal moving/vertical derived support, global CUBE/VAR, and geometric presentation, embedding and base-change coherence remain separate from that fixed two-order comparison.
- The final metric endpoint still needs actual same-map geometric Quillen/GAGA/Faltings–Deligne comparisons. Existing normalized Green results with a supplied positive area do not identify that area with the canonical Faltings area. The numerical comparison must use the fixed original map, not the rejected universal isometry-degree bridge.

No additional projective or Green predecessor reconstruction is scheduled by this review. The bounded integration pass prioritizes the two-omega comparison, literal zeta-to-jump specialization, and the separate RR-linked affine vertical-fibre adapter. Every new source still requires its own bounded check and audit before being labeled checked.
