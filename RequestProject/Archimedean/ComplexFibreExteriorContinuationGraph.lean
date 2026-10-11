module

public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace
public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinear
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarEstimate

set_option autoImplicit false

/-! The actual geometric continuation relation consists of the inner and
outer traces of original smooth real harmonic exterior fields. The proved
compact-cap estimate forces this linear relation to be single-valued in the
inner-to-outer direction. No abstract boundary operator is supplied. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorContinuationGraphTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
  (a b : ℝ)
  (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
local notation "S" => complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a

/-- The genuine trace-pair map on the actual smooth harmonic exterior space. -/
def complexFibreExteriorContinuationTracePair : S →ₗ[ℝ] H × H :=
  ((complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a).comp (S).subtype).prod
    ((complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b).comp (S).subtype)

/-- The actual continuation graph, generated only by original geometric fields. -/
def complexFibreExteriorContinuationGraph : Submodule ℝ (H × H) :=
  (complexFibreExteriorContinuationTracePair C σ hSmooth P A j a b hBj).range

/-- The graph norm inequality is the proved geometric cap/collar estimate. -/
theorem complexFibreExteriorContinuationGraph_norm_le (hab : a ≤ b)
    (z : H × H) (hz : z ∈ complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj) :
    ‖z.2‖ ≤ ‖z.1‖ := by
  obtain ⟨f, rfl⟩ := hz
  have hf := (mem_complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a f.val).mp f.property
  exact complexFibreSmoothScalar_exterior_circle_norm_outer_le_inner
    C σ hSmooth P A f.val hf.1 j a b hab hBj hf.2

/-- Zero inner trace forces zero outer trace, so the actual relation defines
an operator without any supplied uniqueness theorem. -/
theorem complexFibreExteriorContinuationGraph_vertical_zero (hab : a ≤ b)
    (z : H × H) (hz : z ∈ complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)
    (hzero : z.1 = 0) : z.2 = 0 := by
  have hn := complexFibreExteriorContinuationGraph_norm_le C σ hSmooth P A j a b hBj hab z hz
  rw [hzero, norm_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

end ArithCoh.Archimedean
end
