# Checked native vertical positive twist and same-ideal cancellation

## Exact construction and scope

The [checked all-point native local-rank-one result](ORIGINAL_VERTICAL_COMPONENT_NATIVE_CARTIER_CHECKED_2026-10-15.md) now feeds the generic DRR inverse-cocycle construction directly. For the original component immersion `i` and an actual locally rank-one surface module `N`, the four native wrappers construct common frames for `N` and `immersionIdealSheaf i`, define `N(C_v)` by the inverse ideal cocycle, prove it locally rank one, and supply the specific isomorphism

`sheafTensor (immersionIdealSheaf i) (originalRegularModel_verticalPositiveTwist ... N hN) ≅ N`.

This cancellation uses the original generic cocycle tensor isomorphism; the ideal sheaf is the actual original immersion kernel. The original explicit integral-model, all-stalk regularity and local dimension ≤ 2 assumptions are retained, together with the locally-rank-one assumption on `N`. Native local rank one of the component ideal is derived by the earlier theorem, rather than supplied as an extra model assumption.

A vertical component is not finite flat over the arithmetic base. Accordingly this construction uses generic `CommonFrames` and does not pass the component to a horizontal `RelEffCartierDivisor` record. The legacy `i.ker.IsInvertible` and `i.ker.toModules` wrappers remain unaccepted and are not substituted for the native sheaf.

## Exact generic reuse

`PositiveTwistCommonFramesCore.lean` is the exact nine-declaration generic `section Twist` cut from the original implementation, with only the standalone header/imports/namespace wrapper added. Its declaration bodies, cocycle maps and tensor-isomorphism formulas are unchanged. It supplies `cocF`, `cocG`, `invG`, `invGF`, both locally-rank-one results and `invGTensorIso`, `tensorInvGFIso`, `tensorInvGIso`.

The adapted Faltings source imports the native local-rank-one theorem and this narrow generic core, replaces the old ideal-module wrapper by `immersionIdealSheaf` of the same immersion, and invokes the proved native local rank one. It retains the four original declaration names and intended positive-twist/cancellation role. This is an explicit native API adaptation; compatibility of legacy downstream source-only consumers is not asserted.

The new gate and its complete source/import closure exclude `TwistTensorCore` and later canonical-insertion dependencies. This packet establishes only the independently checked positive-twist/cancellation milestone; it contains no later insertion source or held tensor core.

## Focused compiler and axiom evidence

Lean 4.28.0 with pinned Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Both exact producers and the thirteen-declaration Gate audit completed with exit code 0 in actual session 22095. Every audited declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`.

| Exact checked source | SHA256 |
| --- | --- |
| [PositiveTwistCommonFramesCore.lean](../../RequestProject/DRR/Divisor/PositiveTwistCommonFramesCore.lean) | `b8fe5b0a77c2d9bedb2d44859c79c46a3866e5ca62d09810ee2af8e78e77963b` |
| [OriginalVerticalComponentPositiveTwist.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentPositiveTwist.lean) | `758dd1ba385288db58088a4e6859a4b62c6eb235df63d25b083dd1538315c4e3` |
| [FaltingsOriginalVerticalComponentPositiveTwistGateAudit.lean](../../Verification/FaltingsOriginalVerticalComponentPositiveTwistGateAudit.lean) | `8c6994f881f74c1c6bb5f4761558607823d1cf53dedb52b056d635bd0021f63d` |

| Source-bound receipt | SHA256 |
| --- | --- |
| native_positive_twist | `c39ff3f76da9d37583def6eef283824328dbc0e66e641f451dbae71ac34b70ba` |

| Successful terminal | SHA256 |
| --- | --- |
| PositiveTwistCommonFramesCore.lean | `e0a6a24d93f8921ba8d8f066f8554ddacb37f9b35ddb84605f17a4d0379b5754` |
| OriginalVerticalComponentPositiveTwist.lean | `99b7c62f96b00b9df5a828f9fde6fdc14d4f710286964eeddc6b65d6f09870f2` |
| FaltingsOriginalVerticalComponentPositiveTwistGateAudit.lean | `77a834e4c72f8d17fc346087588f805dce1ca7afc0c3f7342e2ad312ed9979e2` |

Audited declarations:
- `ArithCoh.DRR.Divisor.CommonFrames.cocF`
- `ArithCoh.DRR.Divisor.CommonFrames.cocG`
- `ArithCoh.DRR.Divisor.CommonFrames.invG`
- `ArithCoh.DRR.Divisor.CommonFrames.invGF`
- `ArithCoh.DRR.Divisor.CommonFrames.invG_locallyRankOne`
- `ArithCoh.DRR.Divisor.CommonFrames.invGF_locallyRankOne`
- `ArithCoh.DRR.Divisor.CommonFrames.invGTensorIso`
- `ArithCoh.DRR.Divisor.CommonFrames.tensorInvGFIso`
- `ArithCoh.DRR.Divisor.CommonFrames.tensorInvGIso`
- `ArithCoh.Faltings.Calculus.originalRegularModel_verticalCommonFrames`
- `ArithCoh.Faltings.Calculus.originalRegularModel_verticalPositiveTwist`
- `ArithCoh.Faltings.Calculus.originalRegularModel_verticalPositiveTwist_locallyRankOne`
- `ArithCoh.Faltings.Calculus.originalRegularModel_verticalPositiveTwist_cancel`

## Minimal accepted dependency closure

The immutable preimage is [4975f0001facf94726b92caa5b83d56966ec914a](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/4975f0001facf94726b92caa5b83d56966ec914a), tree `d5ee3f24009bf55763337108ae2123c436dbd1f7`. Fresh full-tree comparison covers all 86 bound sources. Only these three already accepted dependency cores are missing remotely:

| Missing accepted core | SHA256 |
| --- | --- |
| [AffineCommonFramesCore.lean](../../RequestProject/DRR/Divisor/AffineCommonFramesCore.lean) | `49c0c454e37d06e2fea095b2568614efc27f3254504a2ac6ba16f9d3c7b971c2` |
| [PositiveTwistCocycleCore.lean](../../RequestProject/DRR/Divisor/PositiveTwistCocycleCore.lean) | `7a3c4d5d7146e106efdd4bda8578fd1df73b183d6f0d2c70efb519c750e833aa` |
| [TensorLocalFramesCore.lean](../../RequestProject/RelativeCanonical/TensorLocalFramesCore.lean) | `da71b06076dd53937a7e9c57e5d7dbdc7c49d402ca07401951739449a46c02ce` |

The packet adds those three exact dependency sources, the new generic nine-declaration core, the Gate audit and this note; it updates the native positive-twist producer and the bounded active register. Eight paths change. Every other bound source blob and all three toolchain/project configurations match the immutable remote tree.

Preparation revalidated all 21 donor-transfer family bindings and 85 accepted-family receipts, 1,190 project artifacts and 15,612 actual import artifacts. Official runtime imports match the pinned official manifest. Artifact files are verification inputs only. No compiled artifact, unfinished proof candidate, bulk donor merge or additional compiler run is included.

## Remaining acceptance boundary

Same-ideal tensor cancellation does not identify the literal ideal-normalized arrow `N → N(C_v)`. Canonical insertion and its sectionwise tensor-inclusion normalization, the original exact sheaf row and actual restriction-unit compatibility still require their own acceptance. The earlier affine section/inclusion and localized-germ inclusion identities remain checked; they are not reopened here.

Component H¹ remains present. The actual component cohomology and finite-field RR, determinant/volume-exact arithmetic chi increment, adjunction/intersection and terminal arithmetic RR remain open. All unrelated U lines, critical-path items 2–4 and the later insertion/cohomology/RR ledgers are byte-identical. The older module-specific positive-twist audit is not claimed executed. No whole-branch, CI or end-to-end 1984/2021 acceptance is claimed.
