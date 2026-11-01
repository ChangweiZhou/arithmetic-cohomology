module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionChartSupport
public import RequestProject.Archimedean.ChartSupportedCoefficientTest
public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineDbar

/-!
# Actual global smooth line sections localized as chart test functions

The coefficients come from the original section. Their representatives are
multiplied by the proved smooth supported partition pullbacks; values in the
chart equal the literal weight times the original coefficient, while all
values outside the target are zero. Consequently the construction is linear
despite the arbitrary choice of a smooth representative.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibrePartitionCoefficientTest
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight 𝔛 P i)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i)
    (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i)
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
    (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i.val).1)

theorem complexFibrePartitionCoefficientTest_apply
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionCoefficientTest 𝔛 P i f z =
      P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) •
        f.val i.val ⟨z, hz, mem_univ _⟩ := by
  change complexFibrePartitionChartWeight 𝔛 P i z •
    complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val z = _
  rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz]
  rw [(complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i.val).2
    ⟨z, hz, mem_univ _⟩]

theorem complexFibrePartitionCoefficientTest_apply_of_notMem
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionCoefficientTest 𝔛 P i f z = 0 := by
  classical
  change complexFibrePartitionChartWeight 𝔛 P i z •
    complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val z = (0 : ℂ)
  simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

theorem complexFibrePartitionCoefficientTest_tsupport
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    tsupport (complexFibrePartitionCoefficientTest 𝔛 P i f) ⊆
      complexFibrePartitionChartCompact 𝔛 P i :=
  (chartSupportedCoefficientTest_tsupport _ _ _ _ _ _).trans
    (complexFibrePartitionChartWeight_tsupport 𝔛 P i)

def complexFibrePartitionCoefficientTestLinear
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) where
  toFun := complexFibrePartitionCoefficientTest 𝔛 P i
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionCoefficientTest 𝔛 P i (f + g) z =
      complexFibrePartitionCoefficientTest 𝔛 P i f z +
        complexFibrePartitionCoefficientTest 𝔛 P i g z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i (f + g) hz,
        complexFibrePartitionCoefficientTest_apply 𝔛 P i f hz,
        complexFibrePartitionCoefficientTest_apply 𝔛 P i g hz]
      exact smul_add _ _ _
    · rw [complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i (f + g) hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i f hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i g hz, add_zero]
  map_smul' a f := by
    apply TestFunction.ext
    intro z
    change complexFibrePartitionCoefficientTest 𝔛 P i (a • f) z =
      a • complexFibrePartitionCoefficientTest 𝔛 P i f z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i (a • f) hz,
        complexFibrePartitionCoefficientTest_apply 𝔛 P i f hz]
      exact smul_comm (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z))
        a (f.val i.val ⟨z, hz, mem_univ _⟩)
    · rw [complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i (a • f) hz,
        complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i f hz, smul_zero]

end ArithCoh.Archimedean.AtlasPort