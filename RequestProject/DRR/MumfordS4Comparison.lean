module

public import RequestProject.DRR.MumfordS4ModuliModel

/-!
# Constructed S4 model-comparison quasi-isomorphisms in the moduli API

Unlike the abstract moduli `DetCohomologyInput`, the S4 finite
projective models come with an actual augmentation to a fixed
two-term Čech complex. The existing S4 construction proves that
any two such projective resolutions have a comparison chain map,
that this comparison is a quasi-isomorphism, and that it lies over
the original Čech model up to a specified homotopy.

This file supplies these *genuine maps* to
`Moduli.TwoTermComplex.qisoData` and consequently proves
model independence in the actual `Moduli.detComplexClass`
convention, `FractionRing R`.

This is not the missing comparison from a separate geometric stable
family to the original arithmetic curve: such a comparison still
requires identification of the family and an actual map of its Čech
resolutions. No Mumford normalization or metric is assumed here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.SerreLambda ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.MumfordS4Comparison

universe u

variable {R : Type u} [CommRing R]
  {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {δ : C0 →ₗ[R] C1}

/-- Actual S4 quasi-isomorphism, converted to the moduli API.
The chain maps are precisely the ones returned by the accepted
`projectiveModel_comparison` on the original finite models. -/
theorem actual_moduli_qiso_of_S4_models
    (M N : FiniteProjectiveModel R δ) :
    (MumfordS4ModuliModel.ofFiniteProjectiveModel M).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel N) := by
  let f := projectiveModel_comparison M N
  change ∃ (f0 : M.P0 →ₗ[R] N.P0) (f1 : M.P1 →ₗ[R] N.P1)
    (_ : Module.Projective R N.P1),
    ArithCoh.DRR.IsTwoTermQuasiIso M.d N.d f0 f1
  exact ⟨f.f0, f.f1, inferInstance,
    ArithCoh.DRR.projectIsQuasiIso_to_DRR f
      (projectiveModel_comparison_isQuasiIso M N)⟩

variable [IsDomain R] [IsDedekindDomain R]

/-- The exact moduli determinant is independent of the S4 finite
projective resolution, proved from the actual comparison
quasi-isomorphism rather than postulated Picard equality. -/
theorem moduli_det_eq_of_S4_models
    (M N : FiniteProjectiveModel R δ) :
    ArithCoh.Moduli.detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel M) =
      ArithCoh.Moduli.detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel N) :=
  ArithCoh.Moduli.detComplexClass_of_qiso
    (actual_moduli_qiso_of_S4_models M N)

section Curve

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Any original S4 model is genuinely quasi-isomorphic to the
independently chosen S4 common Čech model on the original curve.
This is the map-producing part of the Hodge determinant bridge. -/
theorem actual_moduli_qiso_to_chosen_curve_model
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C L)) :
    (MumfordS4ModuliModel.ofFiniteProjectiveModel M).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel
        (commonCechFiniteModel C L hL)) :=
  actual_moduli_qiso_of_S4_models M (commonCechFiniteModel C L hL)

/-- Exact S4 moduli determinant transport onto the chosen geometric
model, with no class-normalization hypothesis. -/
theorem moduli_det_eq_chosen_curve_model
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C L)) :
    ArithCoh.Moduli.detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel M) =
      ArithCoh.Moduli.detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel
          (commonCechFiniteModel C L hL)) :=
  moduli_det_eq_of_S4_models M (commonCechFiniteModel C L hL)

end Curve

end ArithCoh.DRR.MumfordS4Comparison
