module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationGeometry
public import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false

/-! Unique continuous extension to the closure of the actual inner trace
range. No density in the full circle L² space is asserted or assumed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance exteriorContinuationClosureTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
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
local notation "S" => complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a

/-- The actual trace range is dense in its own closure. This is a relative
statement and does not identify its closure with all circle L². -/
theorem complexFibreExteriorContinuation_domain_dense :
    DenseRange (Submodule.inclusion (D).le_topologicalClosure) := by
  exact (denseRange_inclusion_iff (D).le_topologicalClosure).mpr subset_rfl

private theorem restriction_bound (hab : a ≤ b) (x : D) :
    ‖complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x‖ ≤
      1 * ‖Submodule.inclusion (D).le_topologicalClosure x‖ := by
  simpa only [one_mul] using complexFibreExteriorContinuationGraph_norm_le
    C σ hSmooth P A j a b hBj hab _
    (complexFibreExteriorContinuationRestriction_graph C σ hSmooth P A j a b hBj hab x)

/-- The bounded continuation extends canonically to the closed actual inner
trace range, a complete subspace of the genuine boundary L² space. -/
def complexFibreExteriorContinuationClosure (hab : a ≤ b) :
    (D).topologicalClosure →L[ℝ] H :=
  (complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab).toLinearMap.extendOfNorm
    (Submodule.inclusion (D).le_topologicalClosure)

/-- The extension agrees with the actual-range continuation. -/
theorem complexFibreExteriorContinuationClosure_eq (hab : a ≤ b) (x : D) :
    complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab
      (Submodule.inclusion (D).le_topologicalClosure x) =
        complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x :=
  LinearMap.extendOfNorm_eq
    (complexFibreExteriorContinuation_domain_dense C σ hSmooth P A j a b hBj)
    ⟨1, restriction_bound C σ hSmooth P A j a b hBj hab⟩ x

/-- Pointwise contraction persists on the completed actual trace range. -/
theorem complexFibreExteriorContinuationClosure_apply_norm_le (hab : a ≤ b)
    (x : (D).topologicalClosure) :
    ‖complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le
    (f := (complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab).toLinearMap)
    (complexFibreExteriorContinuation_domain_dense C σ hSmooth P A j a b hBj)
    1 (restriction_bound C σ hSmooth P A j a b hBj hab) x

/-- The completed actual-range operator still has norm at most one. -/
theorem complexFibreExteriorContinuationClosure_norm_le (hab : a ≤ b) :
    ‖complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul] using
    complexFibreExteriorContinuationClosure_apply_norm_le C σ hSmooth P A j a b hBj hab x

/-- No second continuous linear extension can disagree on the closed actual
range while agreeing on the original geometric trace range. -/
theorem complexFibreExteriorContinuationClosure_unique (hab : a ≤ b)
    (T : (D).topologicalClosure →L[ℝ] H)
    (hT : ∀ x : D, T (Submodule.inclusion (D).le_topologicalClosure x) =
      complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x) :
    complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab = T := by
  apply LinearMap.extendOfNorm_unique
    (complexFibreExteriorContinuation_domain_dense C σ hSmooth P A j a b hBj)
    1 (restriction_bound C σ hSmooth P A j a b hBj hab)
  apply LinearMap.ext
  intro x
  exact hT x

/-- The mean equality extends by continuity of the literal Fourier
coefficient, with no full-boundary solvability premise. -/
theorem complexFibreExteriorContinuationClosure_coeff_zero_eq (hab : a ≤ b)
    (x : (D).topologicalClosure) :
    coeff (complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab x) 0 =
      coeff x.val 0 := by
  refine (complexFibreExteriorContinuation_domain_dense C σ hSmooth P A j a b hBj).induction_on
    (p := fun z => coeff (complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab z) 0 =
      coeff z.val 0) x ?_ ?_
  · exact isClosed_eq
      ((continuous_coeff 0).comp
        (complexFibreExteriorContinuationClosure C σ hSmooth P A j a b hBj hab).continuous)
      ((continuous_coeff 0).comp continuous_subtype_val)
  · intro y
    rw [complexFibreExteriorContinuationClosure_eq]
    exact complexFibreExteriorContinuationRestriction_coeff_zero_eq C σ hSmooth P A j a b hBj hab y

end ArithCoh.Archimedean
end
