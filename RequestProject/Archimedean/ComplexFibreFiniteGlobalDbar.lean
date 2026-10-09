module

public import RequestProject.Archimedean.ComplexFibrePartitionErrorBound
public import RequestProject.Archimedean.ComplexFibreFiniteLocalizedGraph
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The actual global differential on the completed finite coefficient graph

The degree-zero carrier is the closure of the literal finite L2 coefficient
map. The proved bounded partition error extends uniquely to this carrier.
Subtracting that extension from the accepted localized graph derivative gives
a continuous map whose value on every smooth input is exactly the supported
coefficient of the original global line Dolbeault differential.

This is a Banach realization in the accepted finite sup-norm atlas. A Hilbert
realization and the adjoint-side Hodge conclusions are separate steps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteGlobalDbarPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibrePartitionDbarErrorTest_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z =
      chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        f.val i.val ⟨z, hz, mem_univ _⟩ := by
  change _ * complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z = _
  rw [(complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).2
    ⟨z, hz, mem_univ _⟩]

theorem complexFibrePartitionDbarErrorTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz
    ((complexFibrePartitionDbarErrorTest C σ hSmooth L P i f).tsupport_subset h))

def complexFibrePartitionDbarErrorTestLinear
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) where
  toFun := complexFibrePartitionDbarErrorTest C σ hSmooth L P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionDbarErrorTest C σ hSmooth L P i (f + g) z =
      complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z +
        complexFibrePartitionDbarErrorTest C σ hSmooth L P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionDbarErrorTest_apply C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionDbarErrorTest_apply C σ hSmooth L P i f hz,
        complexFibrePartitionDbarErrorTest_apply C σ hSmooth L P i g hz]
      exact mul_add _ _ _
    · rw [complexFibrePartitionDbarErrorTest_apply_of_notMem C σ hSmooth L P i (f + g) hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem C σ hSmooth L P i f hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem C σ hSmooth L P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionDbarErrorTest C σ hSmooth L P i (a • f) z =
      a • complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · rw [complexFibrePartitionDbarErrorTest_apply C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionDbarErrorTest_apply C σ hSmooth L P i f hz]
      exact mul_left_comm _ _ _
    · rw [complexFibrePartitionDbarErrorTest_apply_of_notMem C σ hSmooth L P i (a • f) hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem C σ hSmooth L P i f hz, smul_zero]

def complexFibreFinitePartitionError
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ] (P.frames → ChartL2) :=
  LinearMap.pi (fun i =>
    (chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L i.val)).comp
      (complexFibrePartitionDbarErrorTestLinear C σ hSmooth L P i))

def complexFibreFiniteL2Carrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) : Submodule ℂ (P.frames → ChartL2) :=
  (LinearMap.range (complexFibreFiniteL2Coordinates C σ hSmooth L P)).topologicalClosure

instance (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    CompleteSpace (complexFibreFiniteL2Carrier C σ hSmooth L P) := by
  unfold complexFibreFiniteL2Carrier
  infer_instance

def complexFibreFiniteL2ToCarrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      complexFibreFiniteL2Carrier C σ hSmooth L P :=
  (complexFibreFiniteL2Coordinates C σ hSmooth L P).codRestrict _ (fun f =>
    (LinearMap.range (complexFibreFiniteL2Coordinates C σ hSmooth L P)).le_topologicalClosure
      (LinearMap.mem_range_self _ f))

theorem complexFibreFiniteL2ToCarrier_denseRange
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    DenseRange (complexFibreFiniteL2ToCarrier C σ hSmooth L P) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreFiniteL2Coordinates C σ hSmooth L P)) ⊆
    closure (Set.range (complexFibreFiniteL2Coordinates C σ hSmooth L P))
  exact subset_rfl

/-- Extend the actual smooth partition-error map by its derived norm bound,
along the literal dense coordinate map. -/
def complexFibreFinitePartitionErrorExtension
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreFiniteL2Carrier C σ hSmooth L P →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreFinitePartitionError C σ hSmooth L P).extendOfNorm
    (complexFibreFiniteL2ToCarrier C σ hSmooth L P)

theorem complexFibreFinitePartitionErrorExtension_coe
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreFinitePartitionErrorExtension C σ hSmooth L P
        (complexFibreFiniteL2ToCarrier C σ hSmooth L P f) =
      complexFibreFinitePartitionError C σ hSmooth L P f := by
  obtain ⟨B, _, hb⟩ := exists_complexFibrePartitionDbarError_finiteL2_bound C σ hSmooth L P
  exact LinearMap.extendOfNorm_eq
    (complexFibreFiniteL2ToCarrier_denseRange C σ hSmooth L P) ⟨B, hb⟩ f

theorem complexFibreFiniteLocalizedGraph_input_mem_carrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (g : complexFibreFiniteLocalizedGraph C σ hSmooth L P) :
    complexFibreFiniteLocalizedGraphInput C σ hSmooth L P g ∈
      complexFibreFiniteL2Carrier C σ hSmooth L P := by
  have hc : IsClosed {q : (P.frames → ChartL2) × (P.frames → ChartL2) |
      q.1 ∈ complexFibreFiniteL2Carrier C σ hSmooth L P} :=
    (LinearMap.range (complexFibreFiniteL2Coordinates C σ hSmooth L P)).isClosed_topologicalClosure.preimage
      continuous_fst
  apply (closure_minimal ?_ hc) g.property
  rintro _ ⟨f, rfl⟩
  exact (complexFibreFiniteL2ToCarrier C σ hSmooth L P f).property

def complexFibreFiniteLocalizedGraphInputCarrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreFiniteLocalizedGraph C σ hSmooth L P →L[ℂ]
      complexFibreFiniteL2Carrier C σ hSmooth L P :=
  (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P).codRestrict _
    (complexFibreFiniteLocalizedGraph_input_mem_carrier C σ hSmooth L P)

/-- Correct the literal localized derivative by the actual extended Leibniz
error. Its smooth values are coefficients of the original global differential. -/
def complexFibreFiniteGlobalDbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreFiniteLocalizedGraph C σ hSmooth L P →L[ℂ] (P.frames → ChartL2) :=
  complexFibreFiniteLocalizedGraphDerivative C σ hSmooth L P -
    (complexFibreFinitePartitionErrorExtension C σ hSmooth L P).comp
      (complexFibreFiniteLocalizedGraphInputCarrier C σ hSmooth L P)

def complexFibreFiniteLocalizedGraphOfSmooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreFiniteLocalizedGraph C σ hSmooth L P :=
  ⟨complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P f,
    (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P)).le_topologicalClosure
      (LinearMap.mem_range_self _ f)⟩

/-- Literal agreement with the supported original global line Dolbeault
coefficient, with no supplied carrier equivalence or differential comparison. -/
theorem complexFibreFiniteGlobalDbar_ofSmooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    complexFibreFiniteGlobalDbar C σ hSmooth L P
        (complexFibreFiniteLocalizedGraphOfSmooth C σ hSmooth L P f) i =
      chartTestL2 (complexFibrePartitionDbarTest C σ hSmooth L P i f) := by
  have he := congrFun (complexFibreFinitePartitionErrorExtension_coe C σ hSmooth L P f) i
  change chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)) -
    complexFibreFinitePartitionErrorExtension C σ hSmooth L P
      (complexFibreFiniteL2ToCarrier C σ hSmooth L P f) i = _
  rw [he]
  change chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)) -
    chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f) = _
  rw [complexFibrePartitionCoefficientTest_dbar_split, chartTestL2_add, add_sub_cancel_right]

end ArithCoh.Archimedean
