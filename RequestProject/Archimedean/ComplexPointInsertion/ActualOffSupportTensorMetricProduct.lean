import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
open PointPair ActualSupportedQuotientSwap ActualCrossFibreCompatibility
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [IsSeparated (complexFibreMap C σ)] [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)
  (cN : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
  (g : ℝ) (hg : 0 < g)

/-- Pure-tensor norm product for the genuine reciprocal ideal metric. -/
theorem tensorGreenCore_tmul
    (a : GeometricComplexPointFibre q.val.ker.toModules p.val)
    (b : GeometricComplexPointFibre N p.val) :
    coreNorm (tensorGreenCore C σ p q hne N cN g hg) (a ⊗ₜ[ℂ] b) =
      coreNorm (sectionCartierOffPoleGreenIdealCore (complexFibreMap C σ) q.val p.val
        q.property p.property (point_val_ne C σ p q hne) g hg) a * coreNorm cN b := by
  have hi : coreNorm (sectionCartierOffPoleGreenIdealCore (complexFibreMap C σ) q.val p.val
        q.property p.property (point_val_ne C σ p q hne) g hg) a =
      ‖cartierGeometricPointInclusion q.val.ker p.val a‖ / g :=
    sectionCartierOffPoleGreenIdealCore_norm (complexFibreMap C σ) q.val p.val
      q.property p.property (point_val_ne C σ p q hne) g hg a
  rw [tensorGreenCore, coreWeightedHermitian_norm, hi]
  change coreNorm cN (cartierGeometricPointInclusion q.val.ker p.val a • b) / g = _
  rw [coreNorm_smul]
  ring

end ArithCoh.Archimedean.ComplexPointInsertion.ActualOffSupportFibreTensor
