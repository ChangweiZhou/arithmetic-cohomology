module

public import RequestProject.ProjectiveFiniteness.ArithmeticCurve
public import RequestProject.Projective.ProjectiveCurveAdapter
public import RequestProject.BaseLinear.OKDuality

/-! Unconditional geometric arithmetic-cohomology models and abstract codifferent duality.
No relative dualizing sheaf identification is made here. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.ClosedImmersion
namespace ArithCoh.ProjectiveFiniteness
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  {L : C.X.Modules} {𝔘 : FiniteAffineCover C.X}

/-- Round-4D model construction with both C7 hypotheses discharged. -/
theorem projectiveCurve_OKModel (A : LineBundleAtlas L 𝔘) :
    ∃ M : OKGeomModel (baseHom C.f) L 𝔘,
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) :=
  C.toProperFlatRelativeCurve.curve_OKModel A
    (arithmeticCurve_H0_finite C L (localFrames_of_atlas C L A))
    (arithmeticCurve_H1_finite C L (localFrames_of_atlas C L A))

/-- A specified model, chosen only from the actual geometry and local frames. -/
def projectiveCurveOKModel (A : LineBundleAtlas L 𝔘) :
    OKGeomModel (baseHom C.f) L 𝔘 :=
  (projectiveCurve_OKModel C A).choose

/-- Abstract i ↔ 2-i codifferent duality in all three arithmetic degrees, with
canonical model comparison and no caller-supplied cohomology finiteness. -/
theorem projectiveCurve_OK_codifferentDuality (A : LineBundleAtlas L 𝔘) :
    ∃ M : OKGeomModel (baseHom C.f) L 𝔘,
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) ∧
      FiniteProjectiveModel.CodiffDualityStatement M ∧
      ∀ M' : OKGeomModel (baseHom C.f) L 𝔘,
        FiniteProjectiveModel.CodiffIndependenceStatement M M' :=
  C.toProperFlatRelativeCurve.curve_OK_codifferentDuality A
    (arithmeticCurve_H0_finite C L (localFrames_of_atlas C L A))
    (arithmeticCurve_H1_finite C L (localFrames_of_atlas C L A))

/-- Pointwise genuine local frames suffice: the finite affine atlas is constructed. -/
theorem projectiveCurve_OK_codifferentDuality_of_localFrames
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    ∃ 𝔘 : FiniteAffineCover C.X, ∃ A : LineBundleAtlas L 𝔘,
      ∃ M : OKGeomModel (baseHom C.f) L 𝔘,
        Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
        Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) ∧
        FiniteProjectiveModel.CodiffDualityStatement M ∧
        ∀ M' : OKGeomModel (baseHom C.f) L 𝔘,
          FiniteProjectiveModel.CodiffIndependenceStatement M M' := by
  haveI := arithmeticCurve_compactSpace C
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L hL
  exact ⟨𝔘, A, projectiveCurve_OK_codifferentDuality C A⟩

end ArithCoh.ProjectiveFiniteness
