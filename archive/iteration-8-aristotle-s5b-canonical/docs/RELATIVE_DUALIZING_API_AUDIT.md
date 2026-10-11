# S5B relative canonical line: pinned API audit

Base: accepted S4 proof commit `97ee96adfef2ba5f5631688156936de84533f0aa`, tree `b1dca7a1ca4aa1aa846615f6fcf438523b3afc18`.
Mathlib is pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365` (Lean 4.28.0). No pin change.
This document concerns an arithmetic surface, projective and flat over the ring of integers with one-dimensional fibres. The legacy Lean structure name is retained.

## Exact reusable declarations

- `RingTheory/Ideal/Cotangent.lean`: `Ideal.Cotangent`, `Ideal.toCotangent`, `Ideal.toCotangent_surjective`, `Ideal.toCotangent_eq_zero`, `Ideal.map_toCotangent_ker`. These construct the actual quotient I/I², its quotient-ring module action, and the criterion that a class vanishes precisely in I².
- `RingTheory/Regular/RegularSequence.lean`: `RingTheory.Sequence.IsWeaklyRegular`, `RingTheory.Sequence.IsRegular`, `isWeaklyRegular_cons_iff`, `IsRegular.cons`, `IsRegular.quot_ofList_smul_nontrivial`. These are module-theoretic regular sequences, not scheme lci structure.
- `RingTheory/Extension/Cotangent/Basic.lean`: `Algebra.Extension.cotangentComplex`, `Algebra.Extension.exact_cotangentComplex_toKaehler`, `Algebra.Extension.H1Cotangent`, presentation-map homotopies. These are algebraic two-term conormal/differential constructions; no global determinant or embedding-independence theorem follows without further work.
- `RingTheory/Smooth/StandardSmoothCotangent.lean`: `Algebra.SubmersivePresentation.free_cotangent` proves conormal freeness for a submersive presentation. Smoothness is stronger than lci; this does not handle singular arithmetic surfaces.
- `LinearAlgebra/ExteriorPower/Basic.lean`, `Basis.lean`: `exteriorPower`, `Module.Basis.exteriorPower`. Actual exterior powers and bases induced by genuinely supplied local free frames are available. A global free basis of a nonfree projective module must not be chosen.
- `AlgebraicGeometry/IdealSheaf/Basic.lean`: `Scheme.IdealSheafData`, `.ideal`, `.map_ideal`, `.ideal_le_comap_ideal`, `.ext_of_iSup_eq_top`, ideal products/powers and `Scheme.Hom.ker`. These are compatible ideals on affine opens.
- `AlgebraicGeometry/Morphisms/ClosedImmersion.lean`: `IsClosedImmersion`, `.app_surjective`, `.overEquivIdealSheafData`.
- `AlgebraicGeometry/Modules/Tilde.lean`: actual module-to-sheaf functor `AlgebraicGeometry.tilde`.
- `AlgebraicGeometry/Modules/Sheaf.lean`: `Scheme.Modules.pullback`, `pullbackId`, `pullbackComp`, and restriction comparison.
- `Algebra/Category/ModuleCat/Presheaf/Monoidal.lean`: `PresheafOfModules.Monoidal.tensorObj`, `PresheafOfModules.Monoidal.tensorHom` and the monoidal presheaf category. Tensoring sheaves cannot be identified with pointwise tensoring without proving the sheaf comparison or sheafifying.
- Existing project `ProjectiveTwists/PNTwistMultiplication.lean`: actual section-level `PNTwist_mul`, `PNTwist_localDual`, and restriction compatibility.
- Existing project `ProjectiveTwists/PNTwistP1Comparison.lean`: canonical P¹ comparison, to be reused by S5A's single `omegaPN` definition.

## New actual sheaf tensor infrastructure

The S5B `SheafTensor` module has now checked the sheafified tensor object, identity/composition of tensor maps, transport of sheaf isomorphisms, the sheafification universal property, and left/right unit isomorphisms. It uses the pinned API directly and is shared with S5A's multiplication construction.

## Missing infrastructure verified by source search

No scheme regular-local, Cohen–Macaulay, Gorenstein, regular-immersion or lci morphism package was found under the corresponding names in this pinned tree. `RingTheory/KrullDimension/Regular.lean` concerns dimension changes under regular sequences, not a complete regular-local-ring/lci theorem.

Consequently regular total space + flatness + fibre dimension one cannot currently be discharged by a ready-made declaration. A separate refined arithmetic-surface structure must supply genuine local regular equations for the actual embedding kernel; it may not supply a duality proposition or an arbitrary purported canonical sheaf.

Also missing as ready-made integrated APIs: the conormal sheaf with localization/gluing comparisons; its determinant as an invertible sheaf; the Euler-sequence identification of O(-N-1) with det Ω¹; and comparison of adjunction lines under different projective lci embeddings. Each needs proof. In particular a line attached to one embedding will be labelled `omegaAdj` until independence is proved.

## Implementation order

1. Prove the actual regular-hypersurface conormal calculation from cancellation.
2. Construct affine conormal sheaves and local complete-intersection data tied to actual embedding kernels.
3. Prove local determinant and gluing/transition results and actual invertibility.
4. Isolate and prove intrinsic or embedding-comparison maps before claiming `omegaRel`.

No cohomological Serre duality, trace, two-dimensional adeles or analytic metric theory is introduced here.

## Additional reusable pinned algebraic bridge

`LinearAlgebra/TensorProduct/Quotient.lean` supplies `TensorProduct.quotTensorEquivQuotSMul` and its generator equation. Applied to the ideal module it gives the actual algebraic equivalence `(B/I) ⊗_B I ≃ I/I²`. The scheme-level compatibility of this equivalence with pullback and affine tilde remains a distinct proof obligation.

## Updated constructive bridges and remaining intrinsic comparison

The affine pullback/tilde equivalence and its actual ideal-pullback I/I² specialization are now proved in `AffinePullback`, `AffineConormalComparison`, `AffineSourceConormal`, and `GlobalConormalCharts`. The earlier distinct scheme comparison obligation is therefore discharged. `ArithmeticConormalFrames` removes the auxiliary ideal-quasicoherence premise for the arithmetic surface and proves the global conormal is locally free of rank N−1.

The pinned `RingTheory/Extension/Cotangent/Basic.lean` contains an actual presentation cotangent complex (`Algebra.Extension.cotangentComplex`) and homotopies between presentation maps (`Algebra.Extension.Hom.sub`). These are useful algebraic ingredients for independence, but do not supply a determinant-of-perfect-complex functor on module sheaves or a coherent comparison of the projective adjunction lines. Likewise `KaehlerDifferential.kerCotangentToTensor_toCotangent` gives the genuine differential of an equation class, and `KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` supplies right exactness. Neither by itself proves the intrinsic line comparison demanded by S5B.
