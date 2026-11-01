# Checked principal-Spec frame and genuine original-surface ideal frame

## Exact mathematical scope

This packet checks six producers and two focused Gate audits. It extends the [checked original ideal donor and principal-basis spreading](ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md) to an actual module-sheaf frame on the original surface.

1. The existing scalar-extension/cotangent and principal-tilde-basis donors are reused with their exact accepted module/public headers.
2. `originalVerticalComponent_principalSpecIdealLineFrame` takes an explicit singleton basis of the principal localization of the original ideal's own section module. The accepted canonical `idealAffineTildeIso`, principal tilde-basis frame and `freeOneIso` produce a unit-module-sheaf frame of the actual pulled-back `immersionIdealSheaf i` on that principal Spec.
3. The canonical localization morphism is identified with the genuine surface basic-open immersion by the literal triangle `E.hom ≫ (X.basicOpen r).ι = originalAffinePrincipalLocalizationToSurface X U hU r`. The same-map pullback square holds for every original module sheaf `F`.
4. `originalVerticalComponent_originalBasicOpenIdealLineFrame` descends the frame of the same `immersionIdealSheaf i` to the actual basic-open subscheme. `originalRegularModel_componentIdeal_existsActualOpenLineFrame` yields a containing surface open and a unit-module-sheaf frame at each component point, retaining the explicit original integrality, all-stalk regularity, local dimension ≤ 2 and affine-neighborhood hypotheses.

The target is the original immersion ideal sheaf. No auxiliary replacement line, alternative arithmetic model or supplied Cartier equation is introduced. The result is an on-support module-sheaf frame. Deriving the literal native ring-map-kernel principal/regular equations from this frame and the later tensor-inclusion normalization still require their own accepted proofs. The affine section-to-kernel/inclusion and localized-germ inclusion comparisons are already checked.

## Focused source and audit acceptance

Lean 4.28.0 with pinned Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All six exact producer executions and both Gate audits ended with code 0. The retained first two principal-Spec donor producers and basic-open producer are individually successful stages from earlier partially failing driver attempts; failed stages are not counted as acceptance. Final repair sessions 28350 and 35714 completed with code 0.

The principal-Spec Gate audit covers seven declarations. The actual-open Gate audit covers ten. All seventeen reports contain exactly `propext`, `Classical.choice` and `Quot.sound`. The checked Gate files are the two named below; execution of older module-specific audit files is not claimed.

| Exact checked source | SHA256 |
| --- | --- |
| [ExtensionAffineConormal.lean](../../RequestProject/Archimedean/ExtensionAffineConormal.lean) | `02d8c169a67be9332e683a7e298f532b9aa19012cb75ae32bc1c14b36916f8fb` |
| [PrincipalTildeBasisFrame.lean](../../RequestProject/Archimedean/PrincipalTildeBasisFrame.lean) | `71cc79ec05ce48129c909cfc47365394f15c38fa44818b06f6f0077f09e36d5c` |
| [OriginalVerticalComponentPrincipalSpecLineFrame.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentPrincipalSpecLineFrame.lean) | `48824cdf6bf8027b5568fca5e434d07fd1490c85af507b17fa0769ab718cdec9` |
| [FaltingsOriginalVerticalComponentPrincipalSpecLineFrameGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentPrincipalSpecLineFrameGateAudit.lean) | `d1264482de47248d2c09c80410181c562559812375a83a6f09fd5251fadaf008` |
| [OriginalVerticalComponentPrincipalBasicOpenIso.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentPrincipalBasicOpenIso.lean) | `2a695198d42599b099d2f03f17ea6bfcc824d2f700c1f2d7f5627803dbb3a79f` |
| [OriginalVerticalComponentPrincipalOpenSquare.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentPrincipalOpenSquare.lean) | `6a3a7928e5ddf1dc12a1a4a523512d86dfad048648a4748289c38225afd4bcbc` |
| [OriginalVerticalComponentActualOpenLineFrame.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentActualOpenLineFrame.lean) | `fd350edc87f694329592d85944373f49c3a85f7e995282a5be3ce8579d2a1693` |
| [FaltingsOriginalVerticalComponentActualOpenLineFrameGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentActualOpenLineFrameGateAudit.lean) | `9c49d09cb56a3a43e459e65f065da6bed7dbefd532fdbb8ef94414b94c7a0e66` |

The repairs retain the mathematical hypotheses and conclusions: module/public visibility for two donors; reuse of the accepted affine-ideal and line-frame cores plus `open Module` and public visibility of the existing `Unit ≃ Fin 1` helper; the needed namespace opening for the basic-open comparison; and a derived open-immersion instance obtained by unfolding the already defined composite. The actual-open frame adds only `open Module` and its status annotation.

| Source-bound receipt | SHA256 |
| --- | --- |
| principal_spec verified receipt | `6174d1e338e11da373904e58c3e2263a7d7c2e0a9c3dbc61bcb1cc7d743919e8` |
| actual_open verified receipt | `6c89156b402a90dd3cc577da90acf02e736a4219214b537defd9425587df2950` |

| Successful terminal | SHA256 |
| --- | --- |
| ExtensionAffineConormal.lean | `43150d57869af3a1861672cd546e5e4f198b5764894dd82f0904f2806a9bba00` |
| PrincipalTildeBasisFrame.lean | `d5cdfb8ce810e11742334b342540cfab630fd012e4157a6bb999de915001d6b0` |
| OriginalVerticalComponentPrincipalSpecLineFrame.lean | `93928b471d83d8564e5fbce68d6c8d33ee53f3b122d5f6924740a41f3d7df040` |
| FaltingsOriginalVerticalComponentPrincipalSpecLineFrameGateAudit.lean | `f94abc9b4a7d9519cadc7f56996c63c4a63a7ff9d2ef979fe1d9704cadf7ef3c` |
| OriginalVerticalComponentPrincipalBasicOpenIso.lean | `6654118046c5c541ded831c80a616c4108fb118f054af51b995aed175f1cdace` |
| OriginalVerticalComponentPrincipalOpenSquare.lean | `a6530033f5812a64aa942cc1bd22858f0d195b8c5921101a47c0131a96671c4a` |
| OriginalVerticalComponentActualOpenLineFrame.lean | `6767c7abbf8d5a70da89913402b617092a26bc3afbfe8d3d7093e5c917620c08` |
| FaltingsOriginalVerticalComponentActualOpenLineFrameGateAudit.lean | `b1fd8f023c489b9238603e12e0fdeda49e983e1e819fa702f8190ea6ff68a54c` |

Audited declarations:
- `ArithCoh.Archimedean.algebraExtendScalarsTensorIso`
- `ArithCoh.Archimedean.extensionScalarsCotangentIso`
- `ArithCoh.Archimedean.extensionIdealPullbackCotangentIso`
- `ArithCoh.Archimedean.principalTildeBasisFrame`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_affineIdealSectionsTildeIso`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_principalSpecIdealLineFrame`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsPrincipalSpecLineFrame`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalBasicOpenIso`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsCanonicalPrincipalChart`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalizationToSurface`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalization_range`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalizationOverOpenIso`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalizationOverOpenIso_hom_ι`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalization_originalSheafSquare`
- `ArithCoh.Faltings.Calculus.originalAffinePrincipalLocalization_descentLineFrame`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_originalBasicOpenIdealLineFrame`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsActualOpenLineFrame`

## Bounded accepted dependency transfer

The immutable preimage is [1b5c2406078a1f700599e07b85191895a16e54c9](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/1b5c2406078a1f700599e07b85191895a16e54c9), tree `d42aa8ac45664f377ed7c4ea1515daa04438de6c`. Fresh remote comparison covers the entire 68-source binding. Apart from the six repaired producers and two new Gate audits, only these seven accepted dependency sources are absent and need transfer:

| Missing accepted core | SHA256 |
| --- | --- |
| [AffineOpenSectionsCore.lean](../../RequestProject/ClosedImmersion/AffineOpenSectionsCore.lean) | `0930cac49af64918670647f2b31dc9aae157fa62f9b1fc3a5e94410db3bfab3a` |
| [ConormalChartFrameCore.lean](../../RequestProject/RelativeCanonical/ConormalChartFrameCore.lean) | `3cccded11335ee398599ead2da9ee88b4f071b7d4a1851ae05e89b79c7c58a55` |
| [LCIAtlasCore.lean](../../RequestProject/RelativeCanonical/LCIAtlasCore.lean) | `024f18bd3381fe3165d466c0dda1b93b75310fd1d40f7ab872b37e8a98872a63` |
| [LocalLineFramesCore.lean](../../RequestProject/RelativeCanonical/LocalLineFramesCore.lean) | `96326951ce717d6ab7ed289a8fc05e8ef5d05a4f28b682793fc2fbc57c7c390d` |
| [ModuleRankFramesCore.lean](../../RequestProject/RelativeCanonical/ModuleRankFramesCore.lean) | `6eaed99d91021c9e7b638e4e54d0febd316ad963bffe7a09fb1f88cbbef2bf91` |
| [OriginalRelativeConormalFramesCore.lean](../../RequestProject/RelativeCanonical/OriginalRelativeConormalFramesCore.lean) | `37ef530fe2d73a3495c5f911195a81e621912a052f74c069e48a6f02d06ea6d5` |
| [RegularImmersionConormalChartsCore.lean](../../RequestProject/RelativeCanonical/RegularImmersionConormalChartsCore.lean) | `dc77d162a0abf1e074d1fcc1422db4881375910cbfa3236e10e2859d191f63d9` |

Preparation revalidated 66 accepted-family receipts, all 43 donor-transfer family bindings, 924 project artifacts and 15,532 actual import artifacts. Official-runtime imports match the pinned official manifest. All other bound source blobs already match the immutable remote tree. These artifact files were verification inputs only; this source packet includes no compiled artifacts, bulk donor merge or new proof run. Focused source acceptance does not certify unrelated downstream transitive-import compatibility or a whole-branch build.

## Prescribed stalk matching and the remaining boundary

The earlier theorem matching a principal-localized basis to any prescribed native stalk basis remains checked. Requiring the new frame itself to match that prescribed basis is unnecessary for the present native-equation route: the explicit basis parameter remains available, and an actual ideal-sheaf frame supplies the relevant local module data. This supersedes the earlier matched-frame obligation as a blocker. The missing steps are the frame-to-literal-kernel principal/regular equations and the later native tensor-inclusion normalization. The accepted `immersionIdealSectionsIso_inv_inclusion` and `immersionIdealSectionsToNativeStalkKernel_inclusion` identities remain available; this packet does not reopen them.

The active register upgrades only the four covered Faltings frame-chain entries. Unchanged and still open are native principal/regular ideal equations, off-support unit equations and coverage, global Cartier and global local-rank-one conclusions, native tensor-inclusion/canonical insertion normalization, the exact sheaf row with component H¹, true component cohomology and finite-field RR, volume-exact arithmetic chi, adjunction/intersection and terminal arithmetic RR. Historical uncompiled references to `i.ker.IsInvertible` or `i.ker.toModules` are not accepted interfaces by virtue of this check; subsequent consumers must preserve the actual `immersionIdealSheaf i` and its original inclusion.

All other U-status lines and all later canonical-insertion/cohomology/RR ledgers are retained byte-for-byte. No whole-branch, CI or end-to-end 1984/2021 acceptance is claimed.
