module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionCoefficientTest

/-!
# Exact supported Leibniz comparison with the original line dbar

Both terms are genuine chart test functions: the partition times the original
line dbar coefficient, and the differentiated partition times the original
section coefficient. Their sum is exactly the dbar of the original localized
coefficient, including outside the chart target. No boundedness of the error
on the completed finite L2 atlas is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set Filter

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {Ω : Opens ℂ}

theorem chartSupportedComplexCoefficient_contDiff {χ F : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ω) (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiff ℝ ∞ (fun z => χ z * F z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hF.contDiffAt (Ω.isOpen.mem_nhds (hs hz)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change χ y = 0 at hy
      simp only [hy, zero_mul])

def chartSupportedComplexCoefficientTest (χ : 𝓓(Ω, ℂ)) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F Ω) : 𝓓(Ω, ℂ) where
  toFun z := χ z * F z
  contDiff' := chartSupportedComplexCoefficient_contDiff χ.contDiff χ.tsupport_subset hF
  hasCompactSupport' := χ.hasCompactSupport.mul_right
  tsupport_subset' := tsupport_mul_subset_left.trans χ.tsupport_subset

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibrePartitionComplexWeightTest
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) where
  toFun z := (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i)
  hasCompactSupport' := (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)
  tsupport_subset' := (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight 𝔛 P i)).trans
      ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
        (complexFibrePartitionChartCompact_subset 𝔛 P i))

theorem complexFibreLineZeroRepresentative_dbar_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (localDbar (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i))
      (complexFibreLineFrameChart 𝔛 i).target := by
  intro z hz
  have hF := complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 ⊤ f i z
    ⟨hz, mem_univ _⟩
  have hD := hF.fderiv_right (m := ∞) (by simp)
  exact ((dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD).contDiffWithinAt

/-- The actual supported coefficient of the original line dbar. -/
def complexFibrePartitionDbarTest
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight 𝔛 P i)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i)
    (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i)
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
    (localDbar (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val))
    (complexFibreLineZeroRepresentative_dbar_contDiffOn 𝔛 f i.val)

/-- The actual zeroth-order error caused by differentiating the partition. -/
def complexFibrePartitionDbarErrorTest
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedComplexCoefficientTest
    (chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i))
    (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i.val).1)

theorem complexFibrePartitionDbarTest_apply
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionDbarTest 𝔛 P i f z =
      P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) •
        (complexFibreOpenLineDbar 𝔛 ⊤ f).val i.val ⟨z, hz, mem_univ _⟩ 1 := by
  change complexFibrePartitionChartWeight 𝔛 P i z •
    localDbar (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val) z = _
  rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz,
    complexFibreOpenLineDbar_apply 𝔛 ⊤ f i.val z ⟨hz, mem_univ _⟩]
  simp [localDbarForm, form01, dbarz, Complex.conjCLE_apply]

/-- Exact equality of original test functions, including their zero extension
through the chart boundary. -/
theorem complexFibrePartitionCoefficientTest_dbar_split
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i f) =
      complexFibrePartitionDbarTest 𝔛 P i f +
        complexFibrePartitionDbarErrorTest 𝔛 P i f := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · let ψ := complexFibrePartitionChartWeight 𝔛 P i
    let F := complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val
    have hF := (complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 ⊤ f i.val z
      ⟨hz, mem_univ _⟩).differentiableAt (by simp)
    have hχ := (Complex.ofRealCLM.contDiff.comp
      (complexFibrePartitionChartWeight_contDiff 𝔛 P i)).differentiable
      (by simp) z
    change DifferentiableAt ℝ F z at hF
    change DifferentiableAt ℝ (fun w => (ψ w : ℂ)) z at hχ
    have heq : (fun w => ψ w • F w) = (fun w => (ψ w : ℂ) * F w) := by
      funext w
      exact Complex.real_smul
    change localDbar (fun w => ψ w • F w) z =
      ψ z • localDbar F z + localDbar (fun w => (ψ w : ℂ)) z * F z
    rw [heq, localDbar_mul hχ hF, Complex.real_smul]
    ring
  · have hf0 : chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i f) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz ((chartDbar _
        (complexFibrePartitionCoefficientTest 𝔛 P i f)).tsupport_subset ht))
    have hd0 : complexFibrePartitionDbarTest 𝔛 P i f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        ((complexFibrePartitionDbarTest 𝔛 P i f).tsupport_subset ht))
    have he0 : complexFibrePartitionDbarErrorTest 𝔛 P i f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        ((complexFibrePartitionDbarErrorTest 𝔛 P i f).tsupport_subset ht))
    change chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i f) z =
      complexFibrePartitionDbarTest 𝔛 P i f z +
        complexFibrePartitionDbarErrorTest 𝔛 P i f z
    rw [hf0, hd0, he0, add_zero]

end ArithCoh.Archimedean.AtlasPort