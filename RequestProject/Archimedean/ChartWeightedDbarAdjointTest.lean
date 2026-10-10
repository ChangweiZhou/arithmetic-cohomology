module

public import RequestProject.Archimedean.ChartDbarAdjoint
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual compact test adjoint for scalar density A H and dbar density
H. The normalization follows from the published flat Wirtinger adjoint. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartSmoothMultiplierTest (B : ℂ → ℂ) (hB : ContDiffOn ℝ ∞ B Ω)
    (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) where
  toFun z := B z * f z
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport f
    · exact (hB.contDiffAt (Ω.isOpen.mem_nhds (f.tsupport_subset hz))).mul f.contDiff.contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change f w = 0 at hw
        simp only [hw, mul_zero])
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans f.tsupport_subset

@[simp] theorem chartSmoothMultiplierTest_apply (B : ℂ → ℂ)
    (hB : ContDiffOn ℝ ∞ B Ω) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartSmoothMultiplierTest B hB f z = B z * f z := rfl

theorem chartSmoothMultiplierTest_support (B : ℂ → ℂ)
    (hB : ContDiffOn ℝ ∞ B Ω) (f : 𝓓(Ω, ℂ)) :
    tsupport (chartSmoothMultiplierTest B hB f) ⊆ tsupport f :=
  tsupport_mul_subset_right

variable (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)

def chartLineMetricMulTest (g : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest (fun z => (H z : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hH) g

include hA hH hApos hHpos in
theorem contDiffOn_chartAreaLineInv :
    ContDiffOn ℝ ∞ (fun z => ((A z * H z : ℝ) : ℂ)⁻¹) Ω :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)).inv
    (fun z hz => Complex.ofReal_ne_zero.mpr (mul_pos (hApos z hz) (hHpos z hz)).ne')

def chartWeightedDbarAdjointTest (g : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  -(chartSmoothMultiplierTest (fun z => ((A z * H z : ℝ) : ℂ)⁻¹)
    (contDiffOn_chartAreaLineInv A H hA hH hApos hHpos)
    (chartDpartial Ω (chartLineMetricMulTest H hH g)))

theorem chartWeightedDbarAdjointTest_apply (g : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos g z =
      -(((A z * H z : ℝ) : ℂ)⁻¹ *
        chartDpartial Ω (chartLineMetricMulTest H hH g) z) := rfl

theorem chartWeightedDbarAdjointTest_formalAdjoint (f g : 𝓓(Ω, ℂ)) :
    (∫ z : ℂ, (H z : ℂ) * star (chartDbar Ω f z) * g z) =
      ∫ z : ℂ, ((A z * H z : ℝ) : ℂ) * star (f z) *
        chartWeightedDbarAdjointTest A H hA hH hApos hHpos g z := by
  calc
    _ = chartHermitianPair (chartDbar Ω f) (chartLineMetricMulTest H hH g) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (H z : ℂ) * star (chartDbar Ω f z) * g z =
          star (chartDbar Ω f z) * ((H z : ℂ) * g z)
        ring)
    _ = chartHermitianPair f (-(chartDpartial Ω (chartLineMetricMulTest H hH g))) :=
      chartDbar_formalAdjoint f (chartLineMetricMulTest H hH g)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change star (f z) * (-chartDpartial Ω (chartLineMetricMulTest H hH g) z) =
          ((A z * H z : ℝ) : ℂ) * star (f z) *
            chartWeightedDbarAdjointTest A H hA hH hApos hHpos g z
        rw [chartWeightedDbarAdjointTest_apply]
        by_cases hz : z ∈ Ω
        · have hn : ((A z * H z : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mul_pos (hApos z hz) (hHpos z hz)).ne'
          field_simp [hn] <;> ring
        · have hd : chartDpartial Ω (chartLineMetricMulTest H hH g) z = 0 :=
            image_eq_zero_of_notMem_tsupport
              (fun hs => hz ((chartDpartial Ω (chartLineMetricMulTest H hH g)).tsupport_subset hs))
          simp only [hd, mul_zero, neg_zero])

end ArithCoh.Archimedean
