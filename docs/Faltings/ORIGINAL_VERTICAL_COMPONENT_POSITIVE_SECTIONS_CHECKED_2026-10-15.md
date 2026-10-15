# Checked actual common positive sections, tensor line and component integrality

## Exact nonzero-section endpoint

For the literal original component `X`, its original projective embedding `b := i ≫ C.embedding`, and any actual `L : X.Modules` with `LocallyRankOne L`, the checked theorem produces a natural threshold `m₀`. For every natural `m ≥ m₀`, both

- `preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m`, and
- the same construction with `SheafOfModules.unit X.ringCatSheaf`

have an actual global section different from zero. The common threshold is the maximum of the two independently constructed thresholds. This works over the original finite residue field without assuming it infinite or using point avoidance. The precise twist is the module glued by the inverse image of the canonical projective coordinate-power cocycle; no unspecified replacement twist or abstract Picard representative is substituted.

The component is nonempty because the actual immersion range contains the original height-one point. On a containing inverse-image affine chart, the genuine line-section module is invertible and its faithful action produces a nonzero anchor. Existing projective denominator formulas extend that anchor to compatible coefficients at every sufficiently large power. Actual inverse-image cocycle gluing preserves the anchor, so the resulting global section is genuinely nonzero. Pushforward quasicoherence is derived from the [checked actual component FP endpoint](ORIGINAL_VERTICAL_COMPONENT_PROJECTIVE_LINE_FP_CHECKED_2026-10-15.md), not supplied as an extra assumption. Neither a global section, a global basis, vanishing, target FP nor a constants-field normalization is assumed.

## Genuine tensor identification and actual integrality

For any actual module `F` and scalar cocycle `g` on a covering family `U`, `moduleChartTensorIso` gives the specific sheaf isomorphism

`sheafTensor (chartModule U g) F ≅ moduleChartModule U g F`.

Its map is the sheafification of the actual bilinear section multiplication; pure tensors are sent to the literal scalar-line tuple times the original module section. Its local coordinate formula, restriction compatibility and local bijectivity are checked. Consequently a locally rank-one `F` yields a locally rank-one twisted module, and twisting the actual unit module recovers the same scalar cocycle line. Applying this generic theorem to the actual inverse-image coordinate cocycle identifies the section target with that genuine tensor line. This does not identify the separate held vertical-component canonical insertion map.

`originalVerticalComponent_irreducibleSpace` uses the literal immersion range, the closure of the original singleton point, and the actual closed-immersion topology. Combined with already proved reducedness, `originalVerticalComponent_isIntegral` derives integrality of the same component. Integrality is not added as a hypothesis. No geometric-integrality or constants-field-degree-one assertion follows.

## Exact source scope and repairs

Twelve focused producers cover the affine anchor, denominator extension, inverse-image cocycle/gluing, tensor identification, integrality and two final section producers. Four additional missing already accepted cores supply the existing affine chart-section/H⁰ scalar-action dependencies. No broad donor merge is used.

The sole changed existing source is `OriginalFiniteFieldActualAffineLineSections.lean`. Its imports are narrowed to checked cores; the compact-open intersection uses the current available lemma; its `ChartSec` source annotation is definitionally the same as the original chart-module section type. The original `appLinearEquiv (lineFrameIso ...)` is unchanged. The other new sources retain their reviewed actual section, restriction, scalar and tensor maps. Local elaboration repairs make the meet bounds and module endpoints explicit, beta-reduce the actual identity, and use the correct named implicit singleton argument. The final section audit has only its own header corrected; the eight target declarations are unchanged. No proof was rerun for publication preparation.

The exact existing affine-section invertibility producer is now checked, superseding that one source's historical U entry. The other six sources in the later historical zero-cycle block are not accepted here. The separate finite-generator branch is unnecessary for this endpoint and is omitted: no `FiniteTwistedCoefficientsCore`, local finite-generator cut or broad generation audit is added merely because it shared a successful predecessor gate.

## Successful compiler and axiom evidence

Lean 4.28.0 with Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Every included producer has exact successful source-bound evidence. Five included audits cover 34 declarations (2 + 12 + 10 + 2 + 8); all report exactly `propext`, `Classical.choice` and `Quot.sound`. The three required denominator producers are selected from their larger successful predecessor gate; the unused fourth producer and broad audit source are outside this packet. The retained successful preimage and final-section producer stages remain bound to their own exact source snapshots.

The [compact successful receipt](verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_RECEIPT_2026-10-15.json) records source, terminal, binding, compiler-log and accepted-family hashes for twelve focused producers, four accepted donor cores and five audits. The [successful log evidence](verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_SUCCESS_LOGS_2026-10-15.txt) contains exact selected producer success lines with original line numbers/full-log hashes and all five complete audit logs. Excerpts are labeled; replay job counts are not a whole-branch claim. Failed or precompiler-stopped stages are not published as successful evidence.

| Included checked source | SHA256 |
| --- | --- |
| [SchemeActionCore.lean](../../RequestProject/BaseLinear/SchemeActionCore.lean) | `28fa9c6f50ceb43793a9153b909357eebf76e88e83318b9f61d65d00041358a8` |
| [AffineChartSectionsCore.lean](../../RequestProject/DRR/Divisor/AffineChartSectionsCore.lean) | `aadf020fea29df2bb48cf9639bddadb30968d1a558263ee543af389832d04466` |
| [H0LinearSectionsCore.lean](../../RequestProject/DRR/Divisor/H0LinearSectionsCore.lean) | `c222625352cf7fbba24566ec74cbf09d4e7ad4435724bda0f2bdb47b182a3c8e` |
| [OriginalFiniteFieldActualAffineLineSections.lean](../../RequestProject/Faltings/Calculus/OriginalFiniteFieldActualAffineLineSections.lean) | `923e0c9b44dd2b66d4ddd8d5ae9371a0303515a90a9986f91938cfe09cb62710` |
| [OriginalFiniteFieldAffineNonzeroLineSection.lean](../../RequestProject/Faltings/Calculus/OriginalFiniteFieldAffineNonzeroLineSection.lean) | `902707afbb41333f24a7bdc35d752ef4cbb6d087aa55d94dc053a1e0472032d6` |
| [OriginalVerticalComponentIntegral.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentIntegral.lean) | `ee518ff8146039c13b37e7173cafaec825e6ccb1187e0da4b1c8cb18e57d5cfd` |
| [OriginalVerticalComponentPositiveSections.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentPositiveSections.lean) | `c251cfae362914db9f54c337d9559a73e7029e7274ea3668d28cc0b87c7f35f5` |
| [SheafActionCohomologyCore.lean](../../RequestProject/SheafCohomology/SheafActionCohomologyCore.lean) | `b5c8c46bc4a3311b7c943ac2ad3e463fedb4e43911bdf7637a0e6aafe6f70761` |
| [CoordinateBasicOpenCore.lean](../../RequestProject/TwistGeneration/CoordinateBasicOpenCore.lean) | `94216096e436a5801bb583d36495efd0a7af3912966f3f8eddd4bd8e19801846` |
| [FiniteDenominatorGluingCore.lean](../../RequestProject/TwistGeneration/FiniteDenominatorGluingCore.lean) | `db4d71458ed1c7dd859cc729d10234fb0bbc8e0859a2485c2a017524da60baa4` |
| [ModuleChartTensorCore.lean](../../RequestProject/TwistGeneration/ModuleChartTensorCore.lean) | `6714a7003e3b6cf279959452eb509e6c2d35d90bfc1c57d3a380a0fe5d6779a4` |
| [NonzeroPreimageTwistedSectionsCore.lean](../../RequestProject/TwistGeneration/NonzeroPreimageTwistedSectionsCore.lean) | `96faf672351d5595bdc708135469f44b98d193ee419e535ca96118eda296cbf3` |
| [PreimageChartCocycleCore.lean](../../RequestProject/TwistGeneration/PreimageChartCocycleCore.lean) | `192e67730febe3352357d11bbe7af366beeefb1b2403417c57679528b0afd2be` |
| [PreimageTwistedSectionsCore.lean](../../RequestProject/TwistGeneration/PreimageTwistedSectionsCore.lean) | `724f3bf72f03887f3d946eff891ac430c49320a99cbc4b700a0f4336c4bfe48c` |
| [ProjectiveDenominatorsCore.lean](../../RequestProject/TwistGeneration/ProjectiveDenominatorsCore.lean) | `9b86723cb3ea1ebf26440eb75aebbcf0af086b609717ac1ecc867b912afdf636` |
| [TwistedModuleCore.lean](../../RequestProject/TwistGeneration/TwistedModuleCore.lean) | `a2910bf781b0ac7d6ab1db23725f6e9f2874c81781df8b22efa10e2676cefff3` |
| [FaltingsAffineNonzeroLineSectionGateAudit.lean](../../Verification/FaltingsAffineNonzeroLineSectionGateAudit.lean) | `b29a787d119c7652616e6a34893fa988e585746f3e4a14ddf99d1d3145170dfc` |
| [FaltingsModuleChartTensorGateAudit.lean](../../Verification/FaltingsModuleChartTensorGateAudit.lean) | `8a38833a1ac56ea70328ee56e6ec95e0079f3bca6664be87a2bdb5a0e34c08c1` |
| [FaltingsOriginalVerticalComponentIntegralGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentIntegralGateAudit.lean) | `cbea32f2bb6a0d75ebe57026eecd1b03f5f13d08ac9dff0436b040c0647ffb16` |
| [FaltingsOriginalVerticalComponentPositiveSectionsGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentPositiveSectionsGateAudit.lean) | `a245dcbe983b827b031f8c4136b586e26213b64aa1b15d9d276b9cde8ac3d19d` |
| [FaltingsPreimageTwistedSectionsGateAudit.lean](../../Verification/FaltingsPreimageTwistedSectionsGateAudit.lean) | `ae07488253c97732f74c2bd334d3194de15e42e936f1b35f7c8aaa54a5844066` |

| Successful source-bound gate receipt | SHA256 |
| --- | --- |
| denominator_predecessors | `e0f49c51790a426f91727ff2c78f3105dcf40b3d83072c4733779891dee84f46` |
| affine_nonzero_anchor | `1aeedd5737a7e043674b9f077ffe489a8c60472c797bf6dc313651c3bbaf747d` |
| preimage_gluing | `d298937c6ca5d41bbcb1d604279fdbe581e4f0cb2e3c69387129b88577b50f28` |
| module_chart_tensor | `ebdfc2db9f44eacce4d386d86bf9a973dd7e70c46e00297c45bbca86c5a3e22e` |
| component_integrality | `b17b4f814804db38d69b411d9708c531edd751b93514220de97e0a3f2e8ae294` |
| actual_positive_sections | `7d68894e8ab189db5f39dee4a5279737c3439af0a596ff9127d2a7d6c1a17184` |

| Published evidence | SHA256 |
| --- | --- |
| [ORIGINAL_COMPONENT_POSITIVE_SECTIONS_RECEIPT_2026-10-15.json](verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_RECEIPT_2026-10-15.json) | `4b9a2051fb3b9704cf37447d0fe5b7f1c45d73fbc1cf831b41c156ef96f26e14` |
| [ORIGINAL_COMPONENT_POSITIVE_SECTIONS_SUCCESS_LOGS_2026-10-15.txt](verification/ORIGINAL_COMPONENT_POSITIVE_SECTIONS_SUCCESS_LOGS_2026-10-15.txt) | `1615356fe691295c3f2335ce34dc7654dde86569984e13070892995ea282947c` |

## Minimal receiving closure and remaining boundary

The immutable receiving parent is [96ce6c6751d8ca249ea9ded2d423f1c51f8bda52](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/96ce6c6751d8ca249ea9ded2d423f1c51f8bda52), tree `28de4276aaf191afc3af1ccdcc9a9bd616397d3d`. Fresh full-tree comparison verifies 79 required sources, including the two retained predecessor audit files. Twenty Lean paths are new and one existing producer changes; the other 58 source blobs and all three configurations already match. With this note, the bounded register edit and two evidence files, the packet changes 25 paths.

Preparation revalidated 80 accepted-family receipts, 33 required transfer-family provenance bindings, 1,120 project artifacts and 16,280 actual import artifacts. Successful predecessor validation also inspected seven unneeded bound source files, but they are not added to the receiving closure or payload. Official runtime import hashes match the pinned manifest. Artifacts are verification inputs only; none is uploaded.

The entire required closure excludes held `TwistTensorCore` and native-insertion dependencies. This publication does not release that separate work. Historical later ledgers are byte-identical; the exact affine-section producer exception is recorded above. Other U statuses, component H¹, constants-field degree, horizontal/infinite and terminal 1984/2021 gaps remain.

The next independent section-to-divisor task is to construct the literal zero schemes of these actual nonzero sections and establish their regular/Cartier equations and required finiteness. Nonzero is not nowhere zero. No finite zero scheme, actual component cohomology finiteness, finite-field RR, metrized determinant/volume identity, arithmetic chi increment, adjunction or arithmetic RR is concluded here. No whole-branch or CI acceptance is claimed.
