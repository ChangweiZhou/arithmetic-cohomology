module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationRestriction
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCircleMean

set_option autoImplicit false

/-! The constructed range-domain operator acts by the actual outer geometric
trace and preserves the constant Fourier mode. These properties are derived
from the compact exterior, not supplied as operator hypotheses. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance exteriorContinuationGeometryTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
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

/-- Every graph pair has the actual operator value as its outer component. -/
theorem complexFibreExteriorContinuationRestriction_eq_of_mem (hab : a ≤ b)
    (x : D) (y : H) (hxy : (x.val, y) ∈ G) :
    complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x = y := by
  have hdiff := (G).sub_mem
    (complexFibreExteriorContinuationRestriction_graph C σ hSmooth P A j a b hBj hab x) hxy
  have heq := complexFibreExteriorContinuationGraph_vertical_zero
    C σ hSmooth P A j a b hBj hab _ hdiff (sub_self _)
  exact sub_eq_zero.mp heq

/-- The true inner trace of each original exterior field belongs to the
constructed domain, with no surjectivity assertion onto all circle L². -/
theorem complexFibreExteriorContinuation_innerTrace_mem (f : S) :
    complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a f.val ∈ D := by
  exact ⟨complexFibreExteriorContinuationTracePair C σ hSmooth P A j a b hBj f,
    ⟨f, rfl⟩, rfl⟩

/-- The constructed continuation agrees with the actual outer trace of the
same original smooth real harmonic exterior field. -/
theorem complexFibreExteriorContinuationRestriction_actual_trace (hab : a ≤ b) (f : S) :
    complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab
      ⟨complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a f.val,
        complexFibreExteriorContinuation_innerTrace_mem C σ hSmooth P A j a b hBj f⟩ =
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b f.val := by
  apply complexFibreExteriorContinuationRestriction_eq_of_mem
  exact ⟨f, rfl⟩

/-- The geometric trace graph preserves its actual constant Fourier mode. -/
theorem complexFibreExteriorContinuationGraph_coeff_zero_eq (hab : a ≤ b)
    (z : H × H) (hz : z ∈ G) : coeff z.2 0 = coeff z.1 0 := by
  obtain ⟨f, rfl⟩ := hz
  have hf := (mem_complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a f.val).mp f.property
  exact complexFibreSmoothScalar_exterior_circle_coeff_zero_eq
    C σ hSmooth P A f.val hf.1 j a b hab hBj hf.2

/-- Wentworth's mean preservation for the constructed actual-range operator. -/
theorem complexFibreExteriorContinuationRestriction_coeff_zero_eq (hab : a ≤ b) (x : D) :
    coeff (complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x) 0 =
      coeff x.val 0 :=
  complexFibreExteriorContinuationGraph_coeff_zero_eq C σ hSmooth P A j a b hBj hab _
    (complexFibreExteriorContinuationRestriction_graph C σ hSmooth P A j a b hBj hab x)

/-- In particular, the constructed continuation takes actual mean-zero inner
traces to mean-zero outer traces. -/
theorem complexFibreExteriorContinuationRestriction_mean_zero (hab : a ≤ b)
    (x : D) (hx : coeff x.val 0 = 0) :
    coeff (complexFibreExteriorContinuationRestriction C σ hSmooth P A j a b hBj hab x) 0 = 0 := by
  rw [complexFibreExteriorContinuationRestriction_coeff_zero_eq, hx]

end ArithCoh.Archimedean
end
