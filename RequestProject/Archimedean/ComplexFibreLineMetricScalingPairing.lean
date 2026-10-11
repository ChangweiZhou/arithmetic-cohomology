module

public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion

/-! Positive constant rescaling of the actual smooth line coefficient metric.

Multiplying H by d > 0 preserves its smoothness, positivity and genuine frame
transition law. The original section pairing uses A H and the original form
pairing uses H, so both pairings multiply by d. The finite partition, area
density, smooth section/form carriers and coefficients remain the same.

This supplies the actual pairing input for line-metric variation. No completed
transport, operator, spectral, determinant or general anomaly theorem is
asserted here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricScalingPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- A positive constant multiple of the original smooth Hermitian coefficient
metric, with the actual inverse frame transition law proved directly. -/
def complexFibreSmoothLineCoefficientMetricScale
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (d : ℝ) (hd : 0 < d) :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L where
  weight := fun i z => d * H.weight i z
  smooth := fun i => contDiffOn_const.mul (H.smooth i)
  positive := fun i z hz => mul_pos hd (H.positive i z hz)
  transition := by
    intro i j z hz
    rw [H.transition i j z hz]
    ring

theorem complexFibreSmoothLineCoefficientMetricScale_weight
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (d : ℝ) (hd : 0 < d)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd).weight i z =
      d * H.weight i z := rfl

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd

/-- The original section density scales pointwise, with its area A unchanged. -/
theorem complexFibreSupportedLinePairingDensity_lineMetricScale
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A Hd f g i z =
      (d : ℂ) * complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity,
    complexFibreSmoothLineCoefficientMetricScale_weight, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The genuine integrated A H section pairing multiplies by d. -/
theorem complexFibreIntegratedLinePairing_lineMetricScale
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A Hd f g =
      (d : ℂ) * complexFibreIntegratedLinePairing C σ hSmooth L P A H f g := by
  unfold complexFibreIntegratedLinePairing
  simp_rw [complexFibreSupportedLinePairingDensity_lineMetricScale, integral_const_mul]
  exact (Finset.mul_sum _ _ _).symm

/-- The original all-form density uses the same metric H and also scales by d. -/
theorem complexFibreSupportedFormPairingDensity_lineMetricScale
    (alpha beta : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedFormPairingDensity C σ hSmooth L P Hd alpha beta i z =
      (d : ℂ) * complexFibreSupportedFormPairingDensity C σ hSmooth L P H alpha beta i z := by
  simp only [complexFibreSupportedFormPairingDensity,
    complexFibreSmoothLineCoefficientMetricScale_weight, Complex.ofReal_mul]
  ring

/-- The genuine integrated pairing on all original smooth (0,1)-forms
multiplies by d; this pairing has no area-density argument. -/
theorem complexFibreIntegratedFormPairing_lineMetricScale
    (alpha beta : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFormPairing C σ hSmooth L P Hd alpha beta =
      (d : ℂ) * complexFibreIntegratedFormPairing C σ hSmooth L P H alpha beta := by
  unfold complexFibreIntegratedFormPairing
  simp_rw [complexFibreSupportedFormPairingDensity_lineMetricScale, integral_const_mul]
  exact (Finset.mul_sum _ _ _).symm

end ArithCoh.Archimedean
