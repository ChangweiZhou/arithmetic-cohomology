module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationGraph
public import Mathlib.LinearAlgebra.LinearPMap

set_option autoImplicit false

/-! A constructed bounded inner-to-outer restriction operator on the actual
inner trace range of original smooth real harmonic exterior fields. Its
operator norm is at most one. No density or all-boundary solvability claim. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance exteriorContinuationRestrictionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
  (a b : ℝ)
  (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
local notation "G" => complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj
local notation "D" => Submodule.map (LinearMap.fst ℝ H H)
  (complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)

/-- The actual domain is precisely the inner projection of the geometric
trace graph; it is not silently identified with the entire circle L² space. -/
def complexFibreExteriorContinuationRestriction (hab : a ≤ b) : D →L[ℝ] H :=
  ((G).toLinearPMapAux
    (complexFibreExteriorContinuationGraph_vertical_zero C σ hSmooth P A j a b hBj hab)).mkContinuous
    1 (by
      intro x
      have hm := Submodule.valFromGraph_mem
        (complexFibreExteriorContinuationGraph_vertical_zero C σ hSmooth P A j a b hBj hab)
        x.property
      have hn := complexFibreExteriorContinuationGraph_norm_le
        C σ hSmooth P A j a b hBj hab _ hm
      simpa only [one_mul] using hn)

/-- The constructed bounded map really lies in the original geometric graph. -/
theorem complexFibreExteriorContinuationRestriction_graph (hab : a ≤ b) (x : D) :
    (x.val, complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x) ∈ G :=
  Submodule.valFromGraph_mem
    (complexFibreExteriorContinuationGraph_vertical_zero C σ hSmooth P A j a b hBj hab) x.property

/-- Uniform norm-one restriction bound, independent of the two positive radii. -/
theorem complexFibreExteriorContinuationRestriction_norm_le (hab : a ≤ b) :
    ‖complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul] using complexFibreExteriorContinuationGraph_norm_le
    C σ hSmooth P A j a b hBj hab _
    (complexFibreExteriorContinuationRestriction_graph C σ hSmooth P A j a b hBj hab x)

end ArithCoh.Archimedean
end
