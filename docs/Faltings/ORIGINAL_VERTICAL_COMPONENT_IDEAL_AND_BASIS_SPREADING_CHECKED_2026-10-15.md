# Original vertical component: checked ideal donor and matched principal-basis spreading

## Exact scope

Focused acceptance covers two producers and their existing ordinary axiom-audit sources:

- [OriginalVerticalComponentIdealSheafDonor.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentIdealSheafDonor.lean): quasicoherence of the actual original component immersion ideal sheaf, and finite presentation of its actual section module on an affine surface open.
- [OriginalVerticalComponentBasisSpreading.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentBasisSpreading.lean): a singleton basis of the same ideal-section module after a principal localization whose denominator avoids the actual point prime; the corresponding genuine surface basic open contains that component point.

The third spreading theorem, `originalRegularModel_componentIdeal_existsMatchedPrincipalBasis`, retains more than an existential basis: for any specified basis `b` of the ORIGINAL native stalk-map kernel, it produces `r`, `hr` and `b'` with the literal equality, for every index `j`,

`LocalizedModule.lift (.powers r) f (fun s => IsLocalizedModule.map_units f ⟨s.1, SetLike.le_def.mp (Submonoid.powers_le.mpr hr) s.2⟩) (b' j) = b j`,

where `f = immersionIdealSectionsToNativeStalkKernel i U hU z hz`. The target is the actual kernel `RingHom.ker (i.stalkMap z).hom`. The existing genuine finite-presentation and localized-germ theorems supply the localization instances. Original integrality, regularity and local-dimension hypotheses remain explicit.

## Focused compiler and axiom evidence

Lean `4.28.0`, pinned Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Both exact producers were built, and both exact audits executed with terminal exit code 0. The completed execution sessions recorded by the source-bound receipts are 21072 (donor) and 84267 (spreading).

The following five declarations each report exactly `propext`, `Classical.choice`, and `Quot.sound`:

- `ArithCoh.Faltings.Calculus.originalVerticalComponent_idealSheaf_isQuasicoherent`
- `ArithCoh.Faltings.Calculus.originalVerticalComponent_idealSheaf_affineFinitePresentation`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsPrincipalLocalizedBasis`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsBasicOpenBasis`
- `ArithCoh.Faltings.Calculus.originalRegularModel_componentIdeal_existsMatchedPrincipalBasis`

| Item | SHA256 |
| --- | --- |
| Donor source | `448a1cf1db89418c4bc35ec1379e60c94d760347aaafcdb0e4620f4a2c8f318d` |
| [Donor audit](../../Verification/FaltingsOriginalVerticalComponentIdealSheafDonorAudit.lean), unchanged | `ebacd3cc7ce619d6417acb16fb3c40713cfa6879a0c4f2649843d6e07f65d2d4` |
| Donor source-bound verified receipt | `d7368184af87e1685acdcd61a6df5f01b7d030f5189204a6f200cb0a8fe588ea` |
| Donor producer terminal | `276d661ab21ff27720ecc57ec4b90d13d4f332b53aafa0686427bb3bc2bb7061` |
| Donor audit terminal | `6f7a1ea21c9dd3deeee06c79a49d4e8373aef001b59ddb9e29d33a2c7eeafaae` |
| Donor audit output | `54f336230f741ad81839a10480f6f40a6c79a375bd0937e06ab833702f2922f3` |
| Spreading source | `089c2f527b36483c01c05892273475dd1a21e29c743bad2e1f809483bdedae71` |
| [Spreading audit](../../Verification/FaltingsOriginalVerticalComponentBasisSpreadingAudit.lean), unchanged | `7a6ec7a05f71035e8bb0acf2d56a7de075abd76722cd08fdf706aec7762e2a10` |
| Spreading source-bound verified receipt | `45c2633068cb14a5fc5d135029cbdfd60de8b3e91260836c74c5eaa2f4dc14eb` |
| Spreading producer terminal | `25bad7246205500995a64d51ccb39c54128a37c2ff8bbef78d639a08620cd5de` |
| Spreading audit terminal | `30aacf1520019be74fe5a82a80fa4eb265c2e04c9a4140862f3b1dc40f448110` |
| Spreading audit output | `320b40e97c12ea08ed6e0a53ad3208a904ee4c2ed3b04c5b6dbe1bec65706957` |

The donor repair uses the already checked closed-immersion QC core theorem, with a module/public header; its signatures and affine finite-presentation proof are unchanged. The spreading repair adds `open Module`, an explicit preimage-membership `change`, and the derived `IsLocalizedModule` local instance in the matched statement. No new caller hypothesis or weaker conclusion was introduced.

## Bounded source dependency transfer

The immutable Faltings preimage is [805b9ffe851caef367d565340b23fddc70d3dddd](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/805b9ffe851caef367d565340b23fddc70d3dddd), tree `b32c77dcfc9c89f535bdcdf1cc9473196a72e5cc`.

The exact QC import closure has 16 accepted source families. Twelve already have byte-identical Git blobs on that preimage. Only these four missing checked sources are included:

| Source | SHA256 |
| --- | --- |
| [AffineKernelPresentationCore.lean](../../RequestProject/TwistGeneration/AffineKernelPresentationCore.lean) | `fd32053dc419d20baf6cdf29171b8264c294ef8f6217f68b35c564aa230ee262` |
| [RestrictionKernelsCore.lean](../../RequestProject/TwistGeneration/RestrictionKernelsCore.lean) | `48e4732811c726850e78e16c6c9bfd5ba4ad32e27f924367c98d524a13317b47` |
| [KernelQuasicoherentCore.lean](../../RequestProject/TwistGeneration/KernelQuasicoherentCore.lean) | `6bda1357130d0544c84bde4da3f18c683d1ee1f37722a6fc5c3d700931e98e6d` |
| [ClosedImmersionPushforwardQuasicoherentCore.lean](../../RequestProject/ClosedImmersion/ClosedImmersionPushforwardQuasicoherentCore.lean) | `266de60a940f5ace3a47005de820f9d6a82d16afdb412a61ab9430b5c1116ee4` |

Preparation independently rehashed all 40 source bindings, 38 accepted family receipts, 532 project artifacts and 15,404 actual import artifacts. Official runtime imports match the pinned official manifest. Existing immutable source blobs match except for the two repaired producers; the four additions are absent at the pinned preimage. Compiled artifacts are verification inputs only and are excluded from this source packet. No bulk merge or extra compiler run is part of preparation.

## Remaining boundary

This upgrades only the exact ideal donor and basis-spreading entries. Every other U/source-only status in the active register is retained. The donor changes its transitive import surface; this focused result does not validate downstream consumers of its former Archimedean import.

A basis over a localization, even with the checked matched-basis equality, is not yet an accepted frame of the genuine ideal sheaf on the actual surface open. Still validate the same-map scheme/basic-open comparison, inclusion-preserving sheaf frame, on-support regular local equation, and complement unit-ideal case. Global `i.ker.IsInvertible`, the original vertical Cartier/twist insertion, component cohomology and finite-field RR, metrized arithmetic chi, adjunction/intersection and terminal arithmetic RR remain open. No whole-branch build, CI acceptance, or end-to-end 1984/2021 claim is made.

