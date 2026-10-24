import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapConnecting

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open ActualSwapCohomology
variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))
  (S : ShortComplex X.Modules) (hS : S.ShortExact)
  [FiniteDimensional ℂ (HR φ S.X₁ 0)] [FiniteDimensional ℂ (HR φ S.X₁ 1)]
  [FiniteDimensional ℂ (HR φ S.X₂ 0)] [FiniteDimensional ℂ (HR φ S.X₂ 1)]
  [FiniteDimensional ℂ (HR φ S.X₃ 0)] [Subsingleton (HR φ S.X₃ 1)]

def sequenceImageInsertion :
    (CohomologyLine (HR φ S.X₁ 0) (HR φ S.X₁ 1) ⊗[ℂ]
      TopExterior (HR φ S.X₃ 0)) ≃ₗ[ℂ] CohomologyLine (HR φ S.X₂ 0) (HR φ S.X₂ 1) :=
  imageFiveTermInsertion (A₀ := HR φ S.X₁ 0) (B₀ := HR φ S.X₂ 0)
    (Q := HR φ S.X₃ 0) (A₁ := HR φ S.X₁ 1) (B₁ := HR φ S.X₂ 1) (PointPair.seqF φ S 0) (PointPair.seqG φ S 0)
    (PointPair.seqδ φ S hS) (PointPair.seqF φ S 1)
    (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
    (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
    (PointPair.seqF_one_surjective φ S hS)

variable (S' : ShortComplex X.Modules) (hS' : S'.ShortExact)
  [FiniteDimensional ℂ (HR φ S'.X₁ 0)] [FiniteDimensional ℂ (HR φ S'.X₁ 1)]
  [FiniteDimensional ℂ (HR φ S'.X₂ 0)] [FiniteDimensional ℂ (HR φ S'.X₂ 1)]
  [FiniteDimensional ℂ (HR φ S'.X₃ 0)] [Subsingleton (HR φ S'.X₃ 1)]

def firstDeterminantTransport (s : S ≅ S') :
    cohomologyLine φ S.X₁ ≃ₗ[ℂ] cohomologyLine φ S'.X₁ :=
  determinantEquiv φ (ShortComplex.π₁.mapIso s)

def middleDeterminantTransport (s : S ≅ S') :
    cohomologyLine φ S.X₂ ≃ₗ[ℂ] cohomologyLine φ S'.X₂ :=
  determinantEquiv φ (ShortComplex.π₂.mapIso s)

def quotientExteriorTransport (s : S ≅ S') :
    TopExterior (HR φ S.X₃ 0) ≃ₗ[ℂ] TopExterior (HR φ S'.X₃ 0) :=
  topExteriorTransport (cohomologyEquiv φ (ShortComplex.π₃.mapIso s) 0)

def sequenceImageInsertionNaturalityRaw (s : S ≅ S') :=
  imageFiveTermInsertion_naturality
    (A0 := HR φ S.X₁ 0) (B0 := HR φ S.X₂ 0) (Q := HR φ S.X₃ 0)
    (A1 := HR φ S.X₁ 1) (B1 := HR φ S.X₂ 1)
    (A0' := HR φ S'.X₁ 0) (B0' := HR φ S'.X₂ 0) (Q' := HR φ S'.X₃ 0)
    (A1' := HR φ S'.X₁ 1) (B1' := HR φ S'.X₂ 1)
    (PointPair.seqF φ S 0) (PointPair.seqG φ S 0) (PointPair.seqδ φ S hS) (PointPair.seqF φ S 1)
    (PointPair.seqF φ S' 0) (PointPair.seqG φ S' 0) (PointPair.seqδ φ S' hS') (PointPair.seqF φ S' 1)
    (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
    (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS) (PointPair.seqF_one_surjective φ S hS)
    (PointPair.seqF_zero_injective φ S' hS') (PointPair.seqFG_exact φ S' hS' 0)
    (PointPair.seqGδ_exact φ S' hS') (PointPair.seqδF_exact φ S' hS') (PointPair.seqF_one_surjective φ S' hS')
    (cohomologyEquiv φ (A := S.X₁) (B := S'.X₁) (ShortComplex.π₁.mapIso s) 0)
    (cohomologyEquiv φ (A := S.X₂) (B := S'.X₂) (ShortComplex.π₂.mapIso s) 0)
    (cohomologyEquiv φ (A := S.X₃) (B := S'.X₃) (ShortComplex.π₃.mapIso s) 0)
    (cohomologyEquiv φ (A := S.X₁) (B := S'.X₁) (ShortComplex.π₁.mapIso s) 1)
    (cohomologyEquiv φ (A := S.X₂) (B := S'.X₂) (ShortComplex.π₂.mapIso s) 1)
    (by change (cohomologyLinearMap φ s.hom.τ₂ 0).comp (cohomologyLinearMap φ S.f 0) =
          (cohomologyLinearMap φ S'.f 0).comp (cohomologyLinearMap φ s.hom.τ₁ 0)
        rw [← map_comp, ← map_comp, s.hom.comm₁₂])
    (by change (cohomologyLinearMap φ s.hom.τ₃ 0).comp (cohomologyLinearMap φ S.g 0) =
          (cohomologyLinearMap φ S'.g 0).comp (cohomologyLinearMap φ s.hom.τ₂ 0)
        rw [← map_comp, ← map_comp, s.hom.comm₂₃])
    (ActualSwapConnecting.connecting_natural φ hS hS' s.hom)
    (by change (cohomologyLinearMap φ s.hom.τ₂ 1).comp (cohomologyLinearMap φ S.f 1) =
          (cohomologyLinearMap φ S'.f 1).comp (cohomologyLinearMap φ s.hom.τ₁ 1)
        rw [← map_comp, ← map_comp, s.hom.comm₁₂])

theorem sequenceImageInsertion_naturality (s : S ≅ S') :
    (sequenceImageInsertion φ S hS).trans
      (middleDeterminantTransport φ S S' s) =
    (TensorProduct.congr
      (firstDeterminantTransport φ S S' s)
      (quotientExteriorTransport φ S S' s)).trans
        (sequenceImageInsertion φ S' hS') := by
  simpa only [sequenceImageInsertion, firstDeterminantTransport, middleDeterminantTransport,
    quotientExteriorTransport, cohomologyExteriorTransport_eq_determinantEquiv] using
      sequenceImageInsertionNaturalityRaw φ S hS S' hS' s

end ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
