module

public import RequestProject.Archimedean.ComplexFibrePartitionCoefficientTest

/-!
# Exact supported Leibniz comparison with the original line dbar

Both terms are genuine chart test functions: the partition times the original
line dbar coefficient, and the differentiated partition times the original
section coefficient. Their sum is exactly the dbar of the original localized
coefficient, including outside the chart target. No boundedness of the error
on the completed finite L2 atlas is asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionDbarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibrePartitionComplexWeightTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) where
  toFun z := (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i)
  hasCompactSupport' := (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i).comp_left
    (g := fun r : ℝ => (r : ℂ)) (by simp)
  tsupport_subset' := (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
        (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))

theorem complexFibreLineZeroRepresentative_dbar_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i))
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  intro z hz
  have hF := complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L ⊤ f i z
    ⟨hz, mem_univ _⟩
  have hD := hF.fderiv_right (m := ∞) (by simp)
  exact ((dbarCoefficient.restrictScalars ℝ).contDiff.contDiffAt.comp z hD).contDiffWithinAt

/-- The actual supported coefficient of the original line dbar. -/
def complexFibrePartitionDbarTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartSupportedCoefficientTest
    (complexFibrePartitionChartWeight C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i)
    (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i)
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
    (localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val))
    (complexFibreLineZeroRepresentative_dbar_contDiffOn C σ hSmooth L f i.val)

/-- The actual zeroth-order error caused by differentiating the partition. -/
def complexFibrePartitionDbarErrorTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℂ) :=
  chartSupportedComplexCoefficientTest
    (chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i))
    (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val)
    (by simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top,
      preimage_univ, inter_univ] using
        (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i.val).1)

theorem complexFibrePartitionDbarTest_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionDbarTest C σ hSmooth L P i f z =
      P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) •
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f).val i.val ⟨z, hz, mem_univ _⟩ 1 := by
  change complexFibrePartitionChartWeight C σ hSmooth L P i z •
    localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z = _
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz,
    complexFibreOpenLineDbar_apply C σ hSmooth L ⊤ f i.val z ⟨hz, mem_univ _⟩]
  simp [localDbarForm, form01, dbarz, Complex.conjCLE_apply]

/-- Exact equality of original test functions, including their zero extension
through the chart boundary. -/
theorem complexFibrePartitionCoefficientTest_dbar_split
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) =
      complexFibrePartitionDbarTest C σ hSmooth L P i f +
        complexFibrePartitionDbarErrorTest C σ hSmooth L P i f := by
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · let ψ := complexFibrePartitionChartWeight C σ hSmooth L P i
    let F := complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val
    have hF := (complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth L ⊤ f i.val z
      ⟨hz, mem_univ _⟩).differentiableAt (by simp)
    have hχ := (Complex.ofRealCLM.contDiff.comp
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i)).differentiable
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
  · have hf0 : chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz ((chartDbar _
        (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)).tsupport_subset ht))
    have hd0 : complexFibrePartitionDbarTest C σ hSmooth L P i f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        ((complexFibrePartitionDbarTest C σ hSmooth L P i f).tsupport_subset ht))
    have he0 : complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        ((complexFibrePartitionDbarErrorTest C σ hSmooth L P i f).tsupport_subset ht))
    change chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) z =
      complexFibrePartitionDbarTest C σ hSmooth L P i f z +
        complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z
    rw [hf0, hd0, he0, add_zero]

end ArithCoh.Archimedean
