module

public import RequestProject.Archimedean.ChartDpartialEnergy
public import RequestProject.Archimedean.ComplexFibrePartitionDbar

/-!
# The literal weighted chart adjoint

For positive smooth real area and metric coefficients A,H, the two actual
pairings have weights AH and H. Integration by parts gives the adjoint
-(AH)^(-1) partial(H omega) on the original compactly supported tests.
This chart result does not assert global descent or identify a weak domain.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartMulRealCoefficient (H : ℂ → ℝ) (hH : ContDiffOn ℝ ∞ H Ω)
    (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  chartSupportedComplexCoefficientTest f (fun z => (H z : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hH)

@[simp] theorem chartMulRealCoefficient_apply (H : ℂ → ℝ)
    (hH : ContDiffOn ℝ ∞ H Ω) (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartMulRealCoefficient H hH f z = f z * (H z : ℂ) := rfl

def chartWeightedDbarAdjoint (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  chartSupportedComplexCoefficientTest
    (-(chartDpartial Ω (chartMulRealCoefficient H hH f)))
    (fun z => ((A z * H z)⁻¹ : ℝ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((hA.mul hH).inv (fun z hz => (mul_pos (hApos z hz) (hHpos z hz)).ne')))

@[simp] theorem chartWeightedDbarAdjoint_apply (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartWeightedDbarAdjoint A H hA hH hApos hHpos f z =
      -(chartDpartial Ω (chartMulRealCoefficient H hH f) z) *
        (((A z * H z)⁻¹ : ℝ) : ℂ) := rfl

/-- The weights are those of the original degree-zero and degree-one pairings. -/
theorem chartWeightedDbar_formalAdjoint (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f g : 𝓓(Ω, ℂ)) :
    (∫ z, (H z : ℂ) * star (chartDbar Ω f z) * g z) =
      ∫ z, ((A z * H z : ℝ) : ℂ) * star (f z) *
        chartWeightedDbarAdjoint A H hA hH hApos hHpos g z := by
  calc
    _ = chartHermitianPair (chartDbar Ω f) (chartMulRealCoefficient H hH g) := by
      unfold chartHermitianPair
      congr 1
      funext z
      rw [chartMulRealCoefficient_apply]
      ring
    _ = chartHermitianPair f (-(chartDpartial Ω (chartMulRealCoefficient H hH g))) :=
      chartDbar_formalAdjoint f (chartMulRealCoefficient H hH g)
    _ = _ := by
      unfold chartHermitianPair
      apply integral_congr_ae
      filter_upwards [] with z
      change star (f z) * (-(chartDpartial Ω (chartMulRealCoefficient H hH g) z)) = _
      rw [chartWeightedDbarAdjoint_apply]
      by_cases hz : z ∈ Ω
      · have hn : (A z * H z : ℝ) ≠ 0 := (mul_pos (hApos z hz) (hHpos z hz)).ne'
        rw [Complex.ofReal_inv]
        have hnC : ((A z * H z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
        field_simp [hnC]
      · have hf : f z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (f.tsupport_subset hs))
        simp only [hf, star_zero, mul_zero, zero_mul]

end ArithCoh.Archimedean
