# Sparkie S4: closing C7 from actual projective geometry

## Status

The principal all-degree C7 theorem and unconditional geometric-model/abstract-duality integration have passed focused Lean checks. All mandatory focused regressions have also passed; final acceptance remains pending. This report is not yet an acceptance certificate: the full repository build, fresh source scan, fresh endpoint axiom audit and exact final source/artifact hashes remain pending.

## Accepted starting point

S4 starts from final accepted PR #7 merge commit `8e3f76b77e114157018b90e70ad137ba8b0bdaae`, tree `39be8aa480862daca08f7cf4284c0b5ed5198df6`. The 269 accepted Lean sources were copied byte-for-byte into a separate workspace. Accepted canonical projective space, twists, affine machinery, Čech resolution, F2 calculation, S3A transport, S3B constructed partial resolutions, linear LES and projective-coefficient comparison are reused.

## Mathematical proof chain

### General quasicoherent affine acyclicity and comparison

`ProjectiveFiniteness/AffineQuasicoherent.lean` proves the existing `LocalizesOn` condition for every actual quasicoherent module on an affine open, via the accepted affine quasicoherent/tilde denominator results. It then applies Aristotle's all-degree affine acyclicity theorem.

`QuasicoherentCech.lean` applies this to every nonempty standard intersection and specializes the existing generic `CechResolution.lean`. Its reusable `projective_cechClass_surjective` and `projective_cechClass_eq_zero_iff` identify actual derived classes with standard-cover cocycles modulo coboundaries. These statements do not restrict the sheaf to a twist. `QuasicoherentH0.lean` supplies the degree-zero companion by reusing the existing sheaf-gluing comparison; no quasicoherence is needed in degree zero.

`QuasicoherentDimension.lean` proves that a cochain concentrated on subsets of cardinality greater than N+1 is zero. For q>N, the actual finite Čech complex is therefore exact in degree q; the comparison gives `canonical_HR_subsingleton_gt_dim`. This includes N=0 and uses no external projective-dimension assertion.

### The zero-dimensional case and resolution terms

`P0Twist.lean` proves that the sole canonical standard open is all of P0 and identifies the actual degree-n section module with the singleton homogeneous Laurent piece, R-linearly on H0. Negative twists are included. Positive-degree vanishing and accepted F2 then give all-degree twist finiteness for every N, without a positivity premise or a Noetherian premise.

`TwistCohomology.lean` transfers finiteness to actual finite categorical sums using the cohomology maps of the canonical inclusions and projections. It proves surjectivity of the finite sum of induced maps from the biproduct identity. The terms are the actual canonical twists, not replacement free modules.

### Dimension shifting through constructed partial resolutions

`DimensionShift.lean` proves `cohomology_finite_of_kernel_step` from exactness of the accepted actual R-linear LES. Over a Noetherian ring, finiteness of Hq(E) and H(q+1)(ker f) implies finiteness of Hq(F), for the actual epimorphism f:E→F.

`ProjectiveCohomology.lean` uses the actual S3B `resolutionKernel`, `resolutionTerm` and `resolutionπ`. The backward induction consumes d actual short exact rows and a finite terminal cohomology module. For q≤N it chooses d=N−q+1, so q+d=N+1. The terminal kernel remains finitely presented and hence quasicoherent; its H(N+1) vanishes by the finite-Čech dimension theorem. If q>N, vanishing applies immediately.

The principal general endpoint is

    projective_fp_sheaf_cohomology_finite

for actual finitely presented sheaves on canonical projective space over a Noetherian ring, in every degree. The proof does not take a resolution as a hypothesis, does not require that a finite resolution terminates, and does not use membership in `TwistResolved` as its principal argument.

### Arithmetic curves and abstract duality

`ArithmeticCurve.lean` applies the general theorem to the actual closed-immersion pushforward of a locally rank-one sheaf. S3A supplies finite presentation from pointwise genuine local frames. The actual all-degree base-linear equivalence transports finiteness back to the curve.

The checked endpoints are `arithmeticCurve_Hq_finite`, `arithmeticCurve_H0_finite`, and `arithmeticCurve_H1_finite`. Their inputs are genuine projective-flat curve geometry and local rank-one frames; no cohomology-finiteness assumption is supplied by the caller.

`ArithmeticModel.lean` feeds the degree-zero and degree-one results into the existing Round-4D construction. `projectiveCurve_OKModel` provides the actual finite-projective model and its H0/H1 comparisons. `projectiveCurve_OK_codifferentDuality` gives all three abstract character-duality degrees and comparison with every other geometric model of the same Čech complex. Its pointwise-local-frame version constructs a finite affine atlas as well.

## Mandatory regressions

The focused-checked regression suite covers:

1. P1 O(n), through the existing canonical R-linear comparison with the established benchmark
2. O(n) on PN, retaining the accepted F2 objects and explicit computations
3. The actual mixed sum O ⊕ O(-1)
4. A concrete nontrivial S3B partial resolution with nonzero first kernel
5. Actual closed-immersion transport in degrees zero and one
6. Arithmetic-curve H0/H1 finiteness
7. Geometric model construction without explicit C7 hypotheses
8. Abstract codifferent duality in all three degrees, with model independence

For item 4, `SpecializedResolutionRegression.lean` uses the explicit two-copy S3B finite-twist presentation O(-1)⊕O(-1)→O(-1) on P1 over the integers. The second inclusion proves that its actual first kernel is nonzero. S3B then constructs a finite-twist presentation of that kernel and splices the next exact partial complex. This is a proved specialization of the S3B presentation construction; no claim is made about the opaque initial choice in the default presentation.

## Acceptance evidence

Pending final completion. Focused checkpoints are separately documented and do not substitute for the full build, fresh source scan, fresh endpoint audit or exact source/artifact verification.

## Scope boundary

The duality is abstract codifferent duality of the finite-projective geometric model. There is no identification here of its reversed dual with RΓ(ω ⊗ L⁻¹ ⊗ dK⁻¹). No relative dualizing sheaf, Grothendieck/Serre duality, Hodge/Dolbeault theory, Quillen metric, DRR, or Stage-2 positivity theorem is claimed. See `NEXT_RELATIVE_DUALITY.md`.
