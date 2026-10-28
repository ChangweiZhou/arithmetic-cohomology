module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionErrorBound
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteLocalizedGraph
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

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibrePartitionDbarErrorTest_apply
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionDbarErrorTest 𝔛 P i f z =
      chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        f.val i.val ⟨z, hz, mem_univ _⟩ := by
  change _ * complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val z = _
  rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i.val).2
    ⟨z, hz, mem_univ _⟩]

theorem complexFibrePartitionDbarErrorTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionDbarErrorTest 𝔛 P i f z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz
    ((complexFibrePartitionDbarErrorTest 𝔛 P i f).tsupport_subset h))

def complexFibrePartitionDbarErrorTestLinear
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) where
  toFun := complexFibrePartitionDbarErrorTest 𝔛 P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionDbarErrorTest 𝔛 P i (f + g) z =
      complexFibrePartitionDbarErrorTest 𝔛 P i f z +
        complexFibrePartitionDbarErrorTest 𝔛 P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionDbarErrorTest_apply 𝔛 P i (f + g) hz,
        complexFibrePartitionDbarErrorTest_apply 𝔛 P i f hz,
        complexFibrePartitionDbarErrorTest_apply 𝔛 P i g hz]
      exact mul_add _ _ _
    · rw [complexFibrePartitionDbarErrorTest_apply_of_notMem 𝔛 P i (f + g) hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem 𝔛 P i f hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem 𝔛 P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionDbarErrorTest 𝔛 P i (a • f) z =
      a • complexFibrePartitionDbarErrorTest 𝔛 P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionDbarErrorTest_apply 𝔛 P i (a • f) hz,
        complexFibrePartitionDbarErrorTest_apply 𝔛 P i f hz]
      exact mul_left_comm _ _ _
    · rw [complexFibrePartitionDbarErrorTest_apply_of_notMem 𝔛 P i (a • f) hz,
        complexFibrePartitionDbarErrorTest_apply_of_notMem 𝔛 P i f hz, smul_zero]

def complexFibreFinitePartitionError
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ] (P.frames → ChartL2) :=
  LinearMap.pi (fun i =>
    (chartTestL2Linear (complexFibreLineFrameTarget 𝔛 i.val)).comp
      (complexFibrePartitionDbarErrorTestLinear 𝔛 P i))

def complexFibreFiniteL2Carrier
    (P : ComplexFibreFiniteFramePartition 𝔛) : Submodule ℂ (P.frames → ChartL2) :=
  (LinearMap.range (complexFibreFiniteL2Coordinates 𝔛 P)).topologicalClosure

instance (P : ComplexFibreFiniteFramePartition 𝔛) :
    CompleteSpace (complexFibreFiniteL2Carrier 𝔛 P) := by
  unfold complexFibreFiniteL2Carrier
  infer_instance

def complexFibreFiniteL2ToCarrier
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      complexFibreFiniteL2Carrier 𝔛 P :=
  (complexFibreFiniteL2Coordinates 𝔛 P).codRestrict _ (fun f =>
    (LinearMap.range (complexFibreFiniteL2Coordinates 𝔛 P)).le_topologicalClosure
      (LinearMap.mem_range_self _ f))

theorem complexFibreFiniteL2ToCarrier_denseRange
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    DenseRange (complexFibreFiniteL2ToCarrier 𝔛 P) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreFiniteL2Coordinates 𝔛 P)) ⊆
    closure (Set.range (complexFibreFiniteL2Coordinates 𝔛 P))
  exact subset_rfl

/-- Extend the actual smooth partition-error map by its derived norm bound,
along the literal dense coordinate map. -/
def complexFibreFinitePartitionErrorExtension
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreFiniteL2Carrier 𝔛 P →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreFinitePartitionError 𝔛 P).extendOfNorm
    (complexFibreFiniteL2ToCarrier 𝔛 P)

theorem complexFibreFinitePartitionErrorExtension_coe
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreFinitePartitionErrorExtension 𝔛 P
        (complexFibreFiniteL2ToCarrier 𝔛 P f) =
      complexFibreFinitePartitionError 𝔛 P f := by
  obtain ⟨B, _, hb⟩ := exists_complexFibrePartitionDbarError_finiteL2_bound 𝔛 P
  exact LinearMap.extendOfNorm_eq
    (complexFibreFiniteL2ToCarrier_denseRange 𝔛 P) ⟨B, hb⟩ f

theorem complexFibreFiniteLocalizedGraph_input_mem_carrier
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (g : complexFibreFiniteLocalizedGraph 𝔛 P) :
    complexFibreFiniteLocalizedGraphInput 𝔛 P g ∈
      complexFibreFiniteL2Carrier 𝔛 P := by
  have hc : IsClosed {q : (P.frames → ChartL2) × (P.frames → ChartL2) |
      q.1 ∈ complexFibreFiniteL2Carrier 𝔛 P} :=
    (LinearMap.range (complexFibreFiniteL2Coordinates 𝔛 P)).isClosed_topologicalClosure.preimage
      continuous_fst
  apply (closure_minimal ?_ hc) g.property
  rintro _ ⟨f, rfl⟩
  exact (complexFibreFiniteL2ToCarrier 𝔛 P f).property

def complexFibreFiniteLocalizedGraphInputCarrier
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreFiniteLocalizedGraph 𝔛 P →L[ℂ]
      complexFibreFiniteL2Carrier 𝔛 P :=
  (complexFibreFiniteLocalizedGraphInput 𝔛 P).codRestrict _
    (complexFibreFiniteLocalizedGraph_input_mem_carrier 𝔛 P)

/-- Correct the literal localized derivative by the actual extended Leibniz
error. Its smooth values are coefficients of the original global differential. -/
def complexFibreFiniteGlobalDbar
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreFiniteLocalizedGraph 𝔛 P →L[ℂ] (P.frames → ChartL2) :=
  complexFibreFiniteLocalizedGraphDerivative 𝔛 P -
    (complexFibreFinitePartitionErrorExtension 𝔛 P).comp
      (complexFibreFiniteLocalizedGraphInputCarrier 𝔛 P)

def complexFibreFiniteLocalizedGraphOfSmooth
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreFiniteLocalizedGraph 𝔛 P :=
  ⟨complexFibreFiniteLocalizedGraphCoordinates 𝔛 P f,
    (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates 𝔛 P)).le_topologicalClosure
      (LinearMap.mem_range_self _ f)⟩

/-- Literal agreement with the supported original global line Dolbeault
coefficient, with no supplied carrier equivalence or differential comparison. -/
theorem complexFibreFiniteGlobalDbar_ofSmooth
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    complexFibreFiniteGlobalDbar 𝔛 P
        (complexFibreFiniteLocalizedGraphOfSmooth 𝔛 P f) i =
      chartTestL2 (complexFibrePartitionDbarTest 𝔛 P i f) := by
  have he := congrFun (complexFibreFinitePartitionErrorExtension_coe 𝔛 P f) i
  change chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i f)) -
    complexFibreFinitePartitionErrorExtension 𝔛 P
      (complexFibreFiniteL2ToCarrier 𝔛 P f) i = _
  rw [he]
  change chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i f)) -
    chartTestL2 (complexFibrePartitionDbarErrorTest 𝔛 P i f) = _
  rw [complexFibrePartitionCoefficientTest_dbar_split, chartTestL2_add, add_sub_cancel_right]

end ArithCoh.Archimedean.AtlasPort