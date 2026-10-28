module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionChartSupport
public import RequestProject.Archimedean.ChartSupportedCoefficientTest
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFormCompletion
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionDbar

/-!
# Actual finite chart tests for all smooth line-valued one-forms

The tests retain the literal partition-weighted evaluation at 1 of the original
form. On the global Dolbeault image they equal the already checked dbar tests.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibrePartitionFormTest
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight 𝔛 P i)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i)
    (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i)
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
    (complexFibreLine01CoefficientRepresentative 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val)
    (complexFibreLine01CoefficientRepresentative_spec 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val).1

theorem complexFibrePartitionFormTest_apply
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionFormTest 𝔛 P i f z =
      P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) •
        f.val i.val ⟨z, hz, mem_univ _⟩ 1 := by
  change complexFibrePartitionChartWeight 𝔛 P i z •
    complexFibreLine01CoefficientRepresentative 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val z = _
  rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz]
  rw [(complexFibreLine01CoefficientRepresentative_spec 𝔛
    (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val).2 ⟨z, hz⟩]
  rfl

theorem complexFibrePartitionFormTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionFormTest 𝔛 P i f z = 0 := by
  classical
  change complexFibrePartitionChartWeight 𝔛 P i z •
    complexFibreLine01CoefficientRepresentative 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val z = (0 : ℂ)
  simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

theorem complexFibrePartitionFormTest_tsupport
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    tsupport (complexFibrePartitionFormTest 𝔛 P i f) ⊆
      complexFibrePartitionChartCompact 𝔛 P i :=
  (chartSupportedCoefficientTest_tsupport _ _ _ _ _ _).trans
    (complexFibrePartitionChartWeight_tsupport 𝔛 P i)

def complexFibrePartitionFormTestLinear
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) where
  toFun := complexFibrePartitionFormTest 𝔛 P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionFormTest 𝔛 P i (f + g) z =
      complexFibrePartitionFormTest 𝔛 P i f z +
        complexFibrePartitionFormTest 𝔛 P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionFormTest_apply 𝔛 P i (f + g) hz,
        complexFibrePartitionFormTest_apply 𝔛 P i f hz,
        complexFibrePartitionFormTest_apply 𝔛 P i g hz]
      exact smul_add _ _ _
    · rw [complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i (f + g) hz,
        complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i f hz,
        complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionFormTest 𝔛 P i (a • f) z =
      a • complexFibrePartitionFormTest 𝔛 P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionFormTest_apply 𝔛 P i (a • f) hz,
        complexFibrePartitionFormTest_apply 𝔛 P i f hz]
      exact smul_comm (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z))
        a (f.val i.val ⟨z, hz, mem_univ _⟩ 1)
    · rw [complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i (a • f) hz,
        complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i f hz, smul_zero]

def complexFibreFiniteFormL2Coordinates
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ] (P.frames → ChartL2) :=
  LinearMap.pi (fun i =>
    (chartTestL2Linear (complexFibreLineFrameTarget 𝔛 i.val)).comp
      (complexFibrePartitionFormTestLinear 𝔛 P i))

theorem complexFibrePartitionFormTest_dbar
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibrePartitionFormTest 𝔛 P i
      (complexFibreOpenLineDbar 𝔛 ⊤ f) =
    complexFibrePartitionDbarTest 𝔛 P i f := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibrePartitionFormTest_apply 𝔛 P i _ hz,
      complexFibrePartitionDbarTest_apply 𝔛 P i f hz]
  · rw [complexFibrePartitionFormTest_apply_of_notMem 𝔛 P i _ hz]
    exact (image_eq_zero_of_notMem_tsupport (fun hs => hz
      ((complexFibrePartitionDbarTest 𝔛 P i f).tsupport_subset hs))).symm

theorem complexFibreFiniteFormL2Coordinates_dbar
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    complexFibreFiniteFormL2Coordinates 𝔛 P
      (complexFibreOpenLineDbar 𝔛 ⊤ f) i =
    chartTestL2 (complexFibrePartitionDbarTest 𝔛 P i f) := by
  change chartTestL2 (complexFibrePartitionFormTest 𝔛 P i _) = _
  rw [complexFibrePartitionFormTest_dbar]

end ArithCoh.Archimedean.AtlasPort