# Checked native Cartier equations and ideal-sheaf local rank one

## Exact native conclusions

The [previous actual-open frame milestone](ORIGINAL_VERTICAL_COMPONENT_ACTUAL_OPEN_FRAME_CHECKED_2026-10-15.md) is extended by seven checked producers and two audits covering thirteen declarations.

`originalRegularModel_componentIdeal_regularLocalEquations` proves the following for the original component immersion `i`: for every point `y : C.X`, there are an original affine open `U`, a section `r` whose actual basic open contains `y`, and a nonzerodivisor `t` in the coordinate ring of `C.X.affineBasicOpen r`, such that the literal ideal `i.ker.ideal (C.X.affineBasicOpen r)` equals `Ideal.span {t}`. On support this comes from the actual ideal-sheaf frame and nonzero original affine kernel. Off support the literal kernel is the unit ideal and the regular equation is 1.

`originalRegularModel_componentImmersionIdeal_locallyRankOne` proves `LocallyRankOne (immersionIdealSheaf (originalVerticalComponentImmersion C x v hx))` on the whole original surface. The off-support unit kernel yields a singleton basis; the checked section/kernel isomorphism and localization at 1 transport it into an actual basic-open unit-module-sheaf frame. Together with the checked on-support frames, this covers every surface point.

Both global native endpoints retain the original explicit integral-model, all-stalk regularity and local dimension ≤ 2 hypotheses. No local equation, Cartier predicate, line frame or determinant relation is supplied as an extra model hypothesis. These are native regular local equations and local rank one of the actual immersion ideal sheaf; neither endpoint asserts the legacy `i.ker.IsInvertible` or `i.ker.toModules` wrapper statements.

## Generic hypothesis correction

The two generic lemmas `originalImmersionIdeal_principalEquationOfLineFrame` and `originalImmersionIdeal_regularEquationOfLineFrame` now explicitly require `[QuasiCompact i]`, as required for the scheme-kernel identity `Scheme.Hom.ker_apply`. This corrects the earlier overly general source statements; it is not merely a namespace/elaboration repair. The actual original component caller derives this instance from its already proved closed immersion, so no new original-model assumption is introduced. The native basis-of-frame construction itself still targets the literal ring-map kernel.

Other narrow repairs include the current singleton-sum lemma, required `Module` namespace openings, use of the already accepted local-frame core, an explicit membership elaboration, and unfolding the native conclusion's local let-binding. The nonzero-affine-ideal source is byte-identical to the immutable remote preimage. The new native equation and local-rank-one modules state their conclusions directly, without importing the legacy ideal-module wrappers. No simultaneous-import compatibility with those old wrappers is claimed.

## Focused compiler and audit evidence

Lean 4.28.0 with pinned Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All seven exact producer executions and both exact audits ended with code 0. Earlier partially failing driver attempts contribute only the explicitly retained successful producer stages; failed stages are not accepted. The final native-equation Gate audit covers eleven declarations and the native-local-rank-one audit covers two. All thirteen report exactly `propext`, `Classical.choice` and `Quot.sound`.

| Exact checked source | SHA256 |
| --- | --- |
| [OriginalVerticalComponentNativeIdealEquation.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentNativeIdealEquation.lean) | `965f59da3d702dd30bd6c988b73f79038490fa565bb6324c82842053243de112` |
| [OriginalVerticalComponentLineFrameEquation.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentLineFrameEquation.lean) | `3b28504dd2a82d32e5e5e7a814816618df54a8e8db43e4d314840225fd6dd1eb` |
| [OriginalVerticalComponentNonzeroAffineIdeal.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentNonzeroAffineIdeal.lean) | `0d94ebff1b266519e48386f3c129cf50d1bb2d12aec4e145c1a6d2a9dbcd6aa3` |
| [OriginalVerticalComponentAwayUnitIdeal.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentAwayUnitIdeal.lean) | `369f11178f905a17a7371e4dac616a511a847182cbcd43f91ba9bdd934dacf1f` |
| [OriginalVerticalComponentAwayCartierEquation.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentAwayCartierEquation.lean) | `b836dd4bb6d5d49aef3860ed72e5fd5a55ca71f06b50539b2cacff5554227904` |
| [OriginalVerticalComponentNativeCartier.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentNativeCartier.lean) | `404ca63c94aa2eda9f01a5e6d3c7bb995e67f409df44d0fcf7a610e5a9f8c543` |
| [FaltingsOriginalVerticalComponentNativeCartierEquationGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentNativeCartierEquationGateAudit.lean) | `86d5436aa8c503a6bb740e6c2217bfaf27a4a9d91311893587407dde896c207d` |
| [OriginalVerticalComponentNativeLocalRankOne.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentNativeLocalRankOne.lean) | `854c2097a970c59cfd6dd749b62398a4db88acf24f65902a02bf8af879878dcf` |
| [FaltingsOriginalVerticalComponentNativeLocalRankOneAudit.lean](../../Verification/FaltingsOriginalVerticalComponentNativeLocalRankOneAudit.lean) | `826109f9abbbc0ef85044b9b22baab7ca5391c0c9e66f27d6b2a5e1c12d3f7c6` |

| Source-bound receipt | SHA256 |
| --- | --- |
| native_equations | `60270a64f5ed5f71977829c91483ac89ba291d2ae819c03f8562ec41df856661` |
| native_rank_one | `5f7d18a65205fb5071b97d906221ebe3d01f4ffeaac2cda31ebb83c68623bafb` |

| Successful terminal | SHA256 |
| --- | --- |
| OriginalVerticalComponentNativeIdealEquation.lean | `e1a1e081578c92001b72df696d3fc242b7ba3fb9a2c0dca1c39c57bdac3a0634` |
| OriginalVerticalComponentLineFrameEquation.lean | `ea667d803db096bdd7d5e7db869b77dabbd90c547334b32123289d7745155f4b` |
| OriginalVerticalComponentNonzeroAffineIdeal.lean | `68bd1df0ca6f8403bb4b0f0903f6f58f71eac148bbf632336a5c98c7331cffac` |
| OriginalVerticalComponentAwayUnitIdeal.lean | `81fd21cd879de2382a5af1288e29d1372c4eaed08f7e3b3ab1057e795a6c9f7f` |
| OriginalVerticalComponentAwayCartierEquation.lean | `a2f4a78c18a3545312d43f7db488e17d397a21711c9d546cfc2327a0d6186ef8` |
| OriginalVerticalComponentNativeCartier.lean | `bf209dbf510a46989de642492e1a1f0a206d1b435674d9129fb7506d18f97cfa` |
| FaltingsOriginalVerticalComponentNativeCartierEquationGateAudit.lean | `94551dbd51ed70ac4437f81aaefb941493384b41e8c326cb3691b9124f50649d` |
| OriginalVerticalComponentNativeLocalRankOne.lean | `bb2580b7fdbc69480dee5ded72e1bfc5b641ef360f57e2bbb6ba48a15027680d` |
| FaltingsOriginalVerticalComponentNativeLocalRankOneAudit.lean | `0453ab639705f5272f5b819331e2caf62c91e4953bb208ded4da245a998ae312` |

Audited declarations:
- `ArithCoh.Faltings.Calculus.originalNativeIdeal_span_of_unitBasis`
- `ArithCoh.Faltings.Calculus.originalNativeIdeal_unitBasis_generator_regular`
- `ArithCoh.Faltings.Calculus.originalImmersionIdeal_nativeBasisOfLineFrame`
- `ArithCoh.Faltings.Calculus.originalImmersionIdeal_principalEquationOfLineFrame`
- `ArithCoh.Faltings.Calculus.originalImmersionIdeal_regularEquationOfLineFrame`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_idealOn_ne_bot_atComponent`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_idealOn_away_eq_top`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_away_exists_affineUnitIdeal`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_away_hasCartierEquation`
- `ArithCoh.Faltings.Calculus.originalRegularModel_component_onSupportCartierEquation`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_regularLocalEquations`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_away_hasNativeSheafLineFrame`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentImmersionIdeal_locallyRankOne`

## Exact source closure and remaining boundary

The immutable preimage is [a9f82cd8054dc2665268173a8d767df3b6219a15](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/a9f82cd8054dc2665268173a8d767df3b6219a15), tree `d22f6c0331f91b7b0ce5becc6bfa2acf218162cf`. Fresh full-tree comparison covers all 75 bound sources. No additional donor transfer is needed. The packet includes three changed existing producers, three new producers, the unchanged checked nonzero-ideal source, two new audits, this note and the bounded active-register update: eleven paths, ten changes.

Preparation revalidated 73 accepted-family receipts, 1,022 project artifacts and 15,560 actual import artifacts. Official runtime imports match the pinned official manifest. All other bound source blobs match the immutable remote tree. Artifact files are verification inputs only; no compiled artifact, unfinished proof candidate, bulk donor merge or additional compiler run is included.

The native regular-equation and all-point local-rank-one geometry is now checked. The accepted affine section/inclusion and localized-germ inclusion identities remain available. The next acceptance work is the native positive-twist and canonical insertion adaptation, including its literal tensor-inclusion normalization and the genuine exact sheaf row. Legacy `IsInvertible`/`toModules` wrappers remain unaccepted and must not be silently substituted for the native module.

The later insertion/cohomology/RR ledgers and all unrelated U lines remain byte-identical. Component H¹ is retained: actual component cohomology and finite-field RR, the determinant/volume-exact arithmetic chi increment, adjunction/intersection and terminal arithmetic RR remain open. No whole-branch, CI or end-to-end 1984/2021 acceptance is claimed.
