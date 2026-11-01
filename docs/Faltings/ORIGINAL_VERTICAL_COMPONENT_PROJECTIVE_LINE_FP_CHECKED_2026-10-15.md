# Checked original-component projective line-pushforward finite presentation

## Exact actual-component endpoint

Let `i` be the literal original vertical-component immersion and `b := i ≫ C.embedding`. The target of `b` is the existing projective space `space (𝓞 K) C.dimension` of the original arithmetic surface. The checked source constructs this exact embedding, proves it is closed, and proves the over-base identity

`b ≫ structureMap (𝓞 K) C.dimension = i ≫ C.f`.

For every sheaf `L` on the actual component with `LocallyRankOne L`, `originalVerticalComponent_anyLine_pushforward_isFinitePresentation` proves

`SheafOfModules.IsFinitePresentation.{0} ((Scheme.Modules.pushforward b).obj L)`.

This is finite presentation on that original projective ambient space, along the specified composed immersion. It is not a conclusion about an arbitrary replacement component or an unspecified pushforward. Compactness is derived from the already constructed proper morphism to the true residue field; separatedness is also derived. Local rank-one frames then produce a finite affine trivializing atlas, which feeds the exact projective pushforward theorem. Neither a finite atlas nor finite presentation, global generation, cohomology finiteness or an RR statement is supplied as an extra component hypothesis. The endpoint uses the existing original-component geometry assumptions; it does not add regularity or integrality assumptions.

## Narrow recovery of existing generic infrastructure

Seven generic cores recover only the required declarations of the existing finite-presentation implementation:

1. `FiniteAffineCoverCore`: actual finite affine cover and line-atlas structures, retaining the original local-coordinate objects.
2. `LineBundleCoherenceCore`: genuine line-sheaf finite presentation and quasicoherence from local frames.
3. `FiniteLineBundleAtlasCore`: a finite affine trivializing atlas from compactness and local frames.
4. `AffineLineBundleCore`: finiteness and finite presentation of actual affine section modules under the stated Noetherian hypotheses.
5. `LineChartModulesCore`: actual closed-immersion affine chart module comparison and scalar finiteness.
6. `LinePushforwardFinitePresentationCore`: canonical affine tilde comparison, finite presentation transport and actual closed-immersion pushforward finite presentation.
7. `ProjectiveLinePushforwardCore`: local Noetherianity of the existing projective-space implementation and the projective pushforward specialization.

These are narrow declaration cuts from existing projective-finiteness infrastructure, not a claim that the historical mathematics was absent. Retained proof bodies and actual maps are reused. The standalone cuts narrow imports and explicitly derive the required universe-matched sheafification instances from the existing Mathlib instance. The generic closed-immersion finite-presentation target is explicitly `.{u}`; the actual component endpoint is explicitly `.{0}`, matching its existing scheme/module universe. These annotations and derived instances add no hypotheses. Unused cohomology, overlap/cocycle and arithmetic-transport declarations are not accepted by this focused gate. Simultaneous-import compatibility with the old broad facades is not asserted.

The component source retains the original embedding/geometry declarations and extracts the actual local-frame, compactness, atlas and FP prefix of the earlier broader arbitrary-line finiteness candidate. The closed-immersion wrapper is unfolded explicitly. The broader cohomology theorem itself is not accepted by this extraction.

## Focused successful evidence

Lean 4.28.0 with pinned Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All eight exact producer executions and both Gate audits ended with code 0. The generic audit covers twenty-four declarations; the component audit covers six. All thirty report exactly `propext`, `Classical.choice` and `Quot.sound`.

The [compact source-bound success receipt](verification/ORIGINAL_COMPONENT_LINE_FP_RECEIPT_2026-10-15.json) records exact source, binding, terminal, compiler-log and accepted-family receipt hashes. The [successful log evidence](verification/ORIGINAL_COMPONENT_LINE_FP_SUCCESS_LOGS_2026-10-15.txt) contains exact selected producer success lines with their original line numbers and full-log hashes, plus both complete audit logs. Producer excerpts are explicitly labeled; replay job counts do not establish a whole-branch build. These published evidence files contain successful stages only.

| Exact checked source | SHA256 |
| --- | --- |
| [FiniteAffineCoverCore.lean](../../RequestProject/Curves/FiniteAffineCoverCore.lean) | `cbaffa751176480ec6844b2a561a33326ef41a5347c4a304c9891437b136c5fa` |
| [LineBundleCoherenceCore.lean](../../RequestProject/ClosedImmersion/LineBundleCoherenceCore.lean) | `6ed6b03f0266f46937cbc5b3804395a51660c4bdfb5352eb34cb99df79d04804` |
| [FiniteLineBundleAtlasCore.lean](../../RequestProject/ClosedImmersion/FiniteLineBundleAtlasCore.lean) | `77f1dbc142d51b12550d3cce11a4e7e85c67ec859972a2fee94b48daeea7a80f` |
| [AffineLineBundleCore.lean](../../RequestProject/ClosedImmersion/AffineLineBundleCore.lean) | `6ebce64a50ace1f1666096d1bb29704388706190162356ef1573ac21d63caa15` |
| [LineChartModulesCore.lean](../../RequestProject/ClosedImmersion/LineChartModulesCore.lean) | `7a9f6cbf17bfb9b67b06ed5173a5614d1549351a72f0207470f49b8b12daa569` |
| [LinePushforwardFinitePresentationCore.lean](../../RequestProject/ClosedImmersion/LinePushforwardFinitePresentationCore.lean) | `049759eaa2ba0eadb392a211eb1bea43646cf144b2f2c1c7131b58c0d564c2ec` |
| [ProjectiveLinePushforwardCore.lean](../../RequestProject/ClosedImmersion/ProjectiveLinePushforwardCore.lean) | `80c83e75817266a7753c51356a139f7c472be5daafe260088bc4a62b82a6b84b` |
| [FaltingsProjectiveLinePushforwardGateAudit.lean](../../Verification/FaltingsProjectiveLinePushforwardGateAudit.lean) | `c1b48166eb018451d49a95bcda6c75086ca0e82a7dd459a1522351139cc87d2a` |
| [OriginalVerticalComponentProjectiveLineFP.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentProjectiveLineFP.lean) | `6f43dfbbfb6789ca90be12c3a9ada2dbba380046a8efc038d2a55b20374ac435` |
| [FaltingsOriginalVerticalComponentProjectiveLineFPGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentProjectiveLineFPGateAudit.lean) | `82a25ccb60a99bce664130d721cb821eccffddee1dc78a350d8167d532ee2334` |

| Source-bound receipt | SHA256 |
| --- | --- |
| generic_line_pushforward_fp | `379db3579c273c04f8c01149fee8d5cd869ac134f7eb94fb71d114f3e5b88a80` |
| original_component_line_fp | `69040abf016bb35a6c9107e92a14721ed18c85caaa8fceaf8f004cc9f673ef04` |

| Successful terminal | SHA256 |
| --- | --- |
| FiniteAffineCoverCore.lean | `21424716584b2a3b8b252d95a116872fb1e5a63127d8c825abfee1433569673a` |
| LineBundleCoherenceCore.lean | `7407fbe93f3dfd4503d39979fb6741cb01cb5748a2dfb7ac9b3d82ba0443f6ad` |
| FiniteLineBundleAtlasCore.lean | `de1b0631ec5d84351a7f82639b8dd564543d593359d80f6b743667f1e8ac7352` |
| AffineLineBundleCore.lean | `e99bdf92a0ecdb3937a61eabd176f63db6b5e48a6fff7b21fe6be6a788d5164a` |
| LineChartModulesCore.lean | `5d96ea59334acd150c238fd1fa21aa8f4832a32f9f0f9686d6450364e811f5ba` |
| LinePushforwardFinitePresentationCore.lean | `3a4fd8e1b2370a15afdf516c0b2fa95d329a079da2eb79d923e878e8614bbe59` |
| ProjectiveLinePushforwardCore.lean | `f910703328237005fbe50d8251d728636a915198ac4d68891153fb8ee70f0f74` |
| FaltingsProjectiveLinePushforwardGateAudit.lean | `ae3c80b8e4f8ace794fba0fa7ea56841d800d07e9ad5c7205614614f67bef4ba` |
| OriginalVerticalComponentProjectiveLineFP.lean | `3691961a2a66b37e192a85d4bee010fbd3fc0e44119b1f939509ce8874e8b19e` |
| FaltingsOriginalVerticalComponentProjectiveLineFPGateAudit.lean | `1e18e546cac665af21bd12fa59f5021a84ce110f461133e5f963d38335c8d9c6` |

| Published evidence | SHA256 |
| --- | --- |
| [ORIGINAL_COMPONENT_LINE_FP_RECEIPT_2026-10-15.json](verification/ORIGINAL_COMPONENT_LINE_FP_RECEIPT_2026-10-15.json) | `bd9d93a65db7c54fdc0b81616395ca285f33f58d0d62d27b814ce97aa6cc454d` |
| [ORIGINAL_COMPONENT_LINE_FP_SUCCESS_LOGS_2026-10-15.txt](verification/ORIGINAL_COMPONENT_LINE_FP_SUCCESS_LOGS_2026-10-15.txt) | `a176c9df077563412316efd42c12df0952cb2c1e1148031429711682f801a5a6` |

## Exact source closure and publication boundary

The immutable receiving preimage is [4ef38541bb502402e3929ebc4ab9a4cf9680b1aa](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/4ef38541bb502402e3929ebc4ab9a4cf9680b1aa), tree `c8478d21ee839efde0bac25bcf3e0a8f8620bb13`. Fresh full-tree comparison covers all 38 bound sources. The eight producers and both audits are new remote paths. The other 28 bound source blobs and all three toolchain/project configurations already match; no extra donor source is needed.

The packet contains fourteen changed paths: ten checked Lean sources, this note, the bounded gap-register update and two compact successful-evidence files. Preparation revalidated 36 accepted-family receipts, 504 project artifacts and 15,372 actual import artifacts. Official runtime imports match the pinned manifest. Artifact files are verification inputs only; no compiled artifacts, unfinished proof candidates, broad donor merge or extra proof run is included.

This independent closure excludes `TwistTensorCore` and held native-insertion sources. Native canonical insertion, sectionwise tensor-inclusion normalization and the actual exact row are not accepted or released by this packet. All existing U lines and the later insertion/cohomology/RR ledgers remain byte-identical.

Finite presentation is a prerequisite, not finite H⁰/H¹ or a nonzero-section theorem. Actual component cohomology, finite-field RR, determinant/volume-exact arithmetic chi, adjunction/intersection and terminal arithmetic RR retain their acceptance gaps. Component H¹ is retained. No whole-branch, CI or end-to-end 1984/2021 acceptance is claimed.
