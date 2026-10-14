# Original arithmetic conormal frame: checked

Focused acceptance finished 2026-10-14 at 20:27:28 UTC on `codex/mumford-branch`.

## Actual original-object result

`arithmeticConormalFrame C j` is now freshly checked for the original LCI projective flat arithmetic curve and its actual regular-immersion atlas. It identifies the restriction of the actual global conormal sheaf with the free sheaf on the actual regular equations. `arithmeticConormal_locallyFree C` and `arithmeticConormal_rank C` establish local freeness and the original codimension rank.

This uses `globalConormalChartIso`, the canonical affine section/pullback and genuine quotient-conormal comparisons, and the previously checked equation-normalized chart frame. Quasicoherence of the actual `immersionIdealSheaf` is derived from the original closed immersion via actual global kernels and closed-immersion direct images. The final arithmetic receiver adds no supplied quasicoherence, basis, frame equality, or replacement conormal premise.

## Exact accepted scope

Six unchanged original producers passed the three focused stages:
- [AffineKernelPresentationCore.lean](../RequestProject/TwistGeneration/AffineKernelPresentationCore.lean), SHA256 `fd32053dc419d20baf6cdf29171b8264c294ef8f6217f68b35c564aa230ee262`.
- [RestrictionKernelsCore.lean](../RequestProject/TwistGeneration/RestrictionKernelsCore.lean), SHA256 `48e4732811c726850e78e16c6c9bfd5ba4ad32e27f924367c98d524a13317b47`.
- [KernelQuasicoherentCore.lean](../RequestProject/TwistGeneration/KernelQuasicoherentCore.lean), SHA256 `6bda1357130d0544c84bde4da3f18c683d1ee1f37722a6fc5c3d700931e98e6d`.
- [ClosedImmersionPushforwardQuasicoherentCore.lean](../RequestProject/ClosedImmersion/ClosedImmersionPushforwardQuasicoherentCore.lean), SHA256 `266de60a940f5ace3a47005de820f9d6a82d16afdb412a61ab9430b5c1116ee4`.
- [AffineOpenSectionsCore.lean](../RequestProject/ClosedImmersion/AffineOpenSectionsCore.lean), SHA256 `0930cac49af64918670647f2b31dc9aae157fa62f9b1fc3a5e94410db3bfab3a`.
- [OriginalRelativeConormalFramesCore.lean](../RequestProject/RelativeCanonical/OriginalRelativeConormalFramesCore.lean), SHA256 `37ef530fe2d73a3495c5f911195a81e621912a052f74c069e48a6f02d06ea6d5`.

The [kernel/restriction audit](../Verification/MumfordKernelPresentationRestrictionAudit.lean), [original ideal quasicoherence audit](../Verification/MumfordOriginalImmersionIdealQuasicoherentAudit.lean), and [original arithmetic conormal audit](../Verification/MumfordOriginalArithmeticConormalFrameAudit.lean) passed. All eleven reports use only `propext`, `Classical.choice`, and `Quot.sound`.

The three-call rounds ended at 20:12:11, 20:19:02, and 20:27:28 UTC. Their receipt SHA256 values are respectively `e9587090636fcfc0f7894161580069943ef027cda32aa27dbcecf122b956bca3`, `33ed05441811363ddea4facbf0cae6029cdf68d27116675474d71fa3283d72ac`, and `59a1241204b024c90dee5f9041f2a1d81208d6a43bd965588b8f34fe56019a54`. The final receiver's 35-source closure reused 32 accepted families, with exact source/artifact and own-header qualification. No whole-branch build was performed.

## Remaining endpoint

This closes the original arithmetic conormal-frame substep of gap 1. Next come the original determinant and inverse-determinant transitions, ambient projective canonical and tensor-line attachment, actual `omegaAdj` and omega/omega-square native H0 P/T specialization. Intrinsic duality, embedding independence, full norm-map/global descent, Mumford-13 and same-map metrics remain separate open obligations. Earlier notes marking the conormal frame or its quasicoherence prerequisite pending are superseded only for this exact checked scope.
