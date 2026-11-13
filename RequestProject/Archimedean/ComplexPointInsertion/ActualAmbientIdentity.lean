import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCanonicalNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointSwapTransport

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualAmbientIdentity
open ActualSwapCohomology SequenceInsertionNaturality ArithCoh.TwistGeneration ComplexPointTotalSwapNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

variable (hne : p ≠ q)

theorem ambientCohomology_identity (j : ℕ) :
    cohomologyEquiv (PointPair.pairBase C σ) (A := N) (B := N)
      (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne)) j =
      LinearEquiv.refl ℂ (pointH C σ N j) := by
  apply LinearEquiv.ext
  intro x
  change cohomologyLinearMap (PointPair.pairBase C σ) (𝟙 N) j x = x
  rw [ActualSwapCohomology.map_id]
  rfl

/-- The ambient raw exterior transport is induced by the original identity. -/
theorem ambientExterior_identity :
    cohomologyExteriorTransport
      (cohomologyEquiv (PointPair.pairBase C σ) (A := N) (B := N)
        (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne)) 0)
      (cohomologyEquiv (PointPair.pairBase C σ) (A := N) (B := N)
        (ShortComplex.π₂.mapIso (originalSequenceSwap C σ p q N hne)) 1) =
      LinearEquiv.refl ℂ (pointLambda C σ N) := by
  rw [ambientCohomology_identity, ambientCohomology_identity,
    cohomologyExteriorTransport_refl]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualAmbientIdentity
