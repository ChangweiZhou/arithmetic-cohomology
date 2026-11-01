# Checked actual regular zero schemes of positive component sections

For the original component X, its literal projective embedding b, an actual locally rank-one module L and every sufficiently positive natural twist m, the checked endpoint produces a genuine nonzero section of `preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m`. It derives a finite affine atlas and constructs the section's actual native closed zero immersion. At every point of X, an affine neighborhood has a nonzerodivisor coordinate generating the literal kernel ideal of that immersion.

The existing common-threshold theorem supplies nonzero sections for L and the structure module at every sufficiently large common m. The new arbitrary-line zero-scheme result applies to each. The exact twist is the already checked inverse-image projective cocycle module and its specific tensor identification; no unspecified replacement line or constants-field normalization is used.

## Construction and assumptions

1. A global section of a genuine line on an integral scheme that vanishes on a nonempty open is zero, using actual frame restrictions and injectivity in integral structure-sheaf rings. Thus every nonempty frame coordinate of a nonzero section is regular. Units are allowed, including the empty zero-scheme case.
2. The principal coordinate ideal is independent of the actual frame and commutes with the original restriction map, using the accepted `lineTransition_apply` equation.
3. On each frame open, these are native ideal-sheaf data. The finite intersection of their actual open-immersion pushforwards has exactly the original coordinate ideal on each atlas chart. Mathlib then constructs the closed subscheme; its literal immersion kernel is identified, rather than a merely isomorphic abstract ideal.
4. The generic regular-zero theorem requires the stated integral, separated line setting. Compactness derives a finite affine trivializing atlas. In the actual component receiver, integrality, separatedness and compactness are proved from the original component geometry; local rank one of the positive twist follows from the checked normalized tensor map. No section, atlas, regular coordinate, zero scheme or finite-over-field conclusion is assumed.

The three generic regularity theorems explicitly retain the necessary `LocallyRankOne L` premise. An earlier candidate omitted that section binder; the accepted statement corrects it. This is a real generic interface correction, not a new assumption on the original component model. The actual positive-twist receiver supplies its derived witness. The existing nonempty-open premise is named and extracted explicitly. Coordinate-ideal repairs add only the already accepted restriction owner, use the transition equation in the correct direction, and make singleton-ideal congruence explicit. The native zero-ideal and final join sources compiled exactly as reviewed.

## Checked sources and evidence

Five producers and four audits are included, covering 21 declarations (3 + 3 + 10 + 5). Lean 4.28.0, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; every stage has a captured zero exit and source-bound terminal. Audit reports use only `propext`, `Classical.choice`, and `Quot.sound`. Successful metadata may contain replayed predecessor linter warnings; those are not new proof failures or extra compiler calls. No whole-branch build or CI success is claimed.

The [compact success receipt](verification/ORIGINAL_COMPONENT_REGULAR_ZERO_SCHEMES_RECEIPT_2026-10-15.json) records exact source, binding, terminal and compiler-log hashes. [Successful log evidence](verification/ORIGINAL_COMPONENT_REGULAR_ZERO_SCHEMES_SUCCESS_LOGS_2026-10-15.txt) includes every complete audit output and clearly labeled producer-success excerpts with original line numbers and full-log hashes. Failed candidates and compiled artifacts are excluded.

| Included source/audit | SHA256 |
| --- | --- |
| [OriginalVerticalComponentSectionZeroSchemes.lean](../../RequestProject/Faltings/Calculus/OriginalVerticalComponentSectionZeroSchemes.lean) | `cc88f6a43ca1f73f26e1a1e7b6308beb9d4be85b4e82558df9fe22bbc46cc4b5` |
| [FiniteFrameSectionIdealCore.lean](../../RequestProject/TwistGeneration/FiniteFrameSectionIdealCore.lean) | `81216dbbdaf6594e27f0992e600497457736a1de209b06027fa471720841feb9` |
| [IntegralLineSectionRegularCore.lean](../../RequestProject/TwistGeneration/IntegralLineSectionRegularCore.lean) | `8f1e120b164f76d08a0e584c22e8b4d456f37c52433646bfaf0e38d81c194f40` |
| [RegularSectionZeroSchemeCore.lean](../../RequestProject/TwistGeneration/RegularSectionZeroSchemeCore.lean) | `1a7449e2165eed293cf9540d86fcd1dbc9fdb0e6e195221e2311c1882e12bc9a` |
| [SectionCoordinateIdealsCore.lean](../../RequestProject/TwistGeneration/SectionCoordinateIdealsCore.lean) | `06bc92e06d0781cd767eaa57890e2922892b28201056f27fb070f2d0254fbb50` |
| [FaltingsComponentRegularZeroSchemesGateAudit.lean](../../Verification/FaltingsComponentRegularZeroSchemesGateAudit.lean) | `67aefc4758089efef0dc1a15a978320f8f75e3fa6d3b65a60d05b6ab6f8c0428` |
| [FaltingsFiniteFrameSectionIdealGateAudit.lean](../../Verification/FaltingsFiniteFrameSectionIdealGateAudit.lean) | `9a6b6791887c0f08d6144123c316fc327b9a789504cd726733c892f1bdb51f5a` |
| [FaltingsIntegralLineSectionRegularGateAudit.lean](../../Verification/FaltingsIntegralLineSectionRegularGateAudit.lean) | `65f5d3c2b7275b0fab3d5aed43e1a9cd571ab8bd51826aa1086e50f39bb56565` |
| [FaltingsSectionCoordinateIdealsGateAudit.lean](../../Verification/FaltingsSectionCoordinateIdealsGateAudit.lean) | `0265e8260002821a1e68d496f8c48d1ab7470f5eb4b233792e1b5cf162a2c5c6` |

## Remaining boundary

The local equations establish the regular Cartier property of the actual zero immersion. They do not establish that its zero scheme is finite over the intrinsic residue field, identify the corresponding cycle-length degree, construct the required actual cohomology comparison, or prove component RR. The target remains chi(L) = deg(L) + chi(O), preserving the constants-field degree and component H1. General arithmetic RR, determinant/volume normalization and metrized comparisons remain open.

The held native insertion/TwistTensorCore dependency is absent from the entire required source closure and remains held separately. No legacy `IsInvertible`/`toModules` wrapper is silently accepted. The historical U ledgers and later insertion/cohomology ledgers remain byte-identical.

The immutable receiving parent is [5fc45f9bf331b18823c784c3f7a1b75035cecf7d](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/5fc45f9bf331b18823c784c3f7a1b75035cecf7d), tree `e8d759bb4d7880a6f8668f30221f9eded28451ef`. All unchanged source/config blobs match that parent; only the five producers, four audits, this note, the bounded gap-register update and two successful-evidence files are added or changed. No donor merge or new branch is needed.
