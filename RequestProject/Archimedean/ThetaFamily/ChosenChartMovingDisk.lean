import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalModuleFrame
import RequestProject.Archimedean.ThetaFamily.AbelMovingPointLogTransition
import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-! The logarithmic annulus is placed in the same actual chosen chart as the
constructed diagonal frame. The canonical unit-frame chart retains that chart's
coordinate and inverse maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance movingDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The canonical unit frame leaves the chosen chart target unchanged. -/
theorem canonicalMovingChart_target :
    (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ p)).target = (d).chart.target := by
  ext z
  simp only [complexFibreLineFrameChart_target, complexFibreCanonicalUnitFrameChart,
    complexFibreGlobalChartAt_target, Set.mem_inter_iff, Set.mem_setOf_eq,
    TopologicalSpace.Opens.mem_top, and_true]

/-- A disk in the constructed diagonal coordinate is an actual Abel chart disk. -/
def chosenMovingDisk (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) : AbelChartDisk C σ hSmooth where
  chart := complexFibreCanonicalUnitFrameChart C σ p
  center := 0
  radius := r
  positive := hr
  subordinate := by rw [canonicalMovingChart_target]; exact hsub

/-- Its moving point is the literal original affine chart inverse, followed by
its existing inclusion into the original curve. -/
theorem chosenMovingDisk_point (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) (q : ℂ) :
    (chosenMovingDisk C σ hSmooth p r hr hsub).movingPoint C σ hSmooth q =
      ComplexFibreAffinePoint.toComplexRationalPoint C σ (d).affineOpen
        ((d).chart.symm q) := by
  rw [AbelChartDisk.movingPoint, chosenMovingDisk,
    complexFibreLineFrameChart_symm_apply]
  rfl

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
