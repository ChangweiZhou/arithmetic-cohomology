module

public import RequestProject.Jorgenson.UniformHeat.WeightedSpectralG
public import RequestProject.Jorgenson.UniformHeat.GlobalEnvelope
public import RequestProject.Jorgenson.ForwardJorgensonPolyakovSurfaceFinal

/-!
# Reduction of `UniformSeeley` to a kernel statement free of chosen constants

`UniformKernelSeeley` asks for the weighted Seeley expansion of the *literal* corrected kernel
`Hcorr_u = measureHeatCorrectedKernel μ Q_u E_u` (no `Classical.choose` in it), with constants
uniform over the conformal family `A_u = e^{uΦ}A`, `u ∈ [0,1]`.

The spectral identification of `Hcorr_u` is available on the *uniform* window coming from
`exists_conformalEnvelopeData` (uniform envelopes) and the generic-window theory of
`UniformHeat/Gen`. Hence `uniformSeeley_of_uniformKernelSeeley`, and
`polyakov_scalar_of_uniformKernelSeeley`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean.UHG

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance reductionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance reductionIndexMeasurable : MeasurableSpace P.frames := ⊤

/-- The weighted Seeley model `(∫Φ dµ_u)/(πt) + (1/12π)∫ΦK_u dµ_u - W_logH(Φ)/(8π)`. -/
def seeleyModel (W : ComplexFibreSmoothWeight C σ hSmooth L) (u t : ℝ) : ℂ :=
  complexFibreWeightedHeatAreaIntegral C σ hSmooth L P (W.conformalArea A u) (W.charts P) /
      ((Real.pi * t : ℝ) : ℂ) +
    complexFibreWeightedCurvatureIntegral C σ hSmooth L P (W.conformalArea A u) (W.charts P) /
      ((12 * Real.pi : ℝ) : ℂ) -
    complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P) /
      ((8 * Real.pi : ℝ) : ℂ)

/-- **Uniform kernel Seeley bound**: the weighted diagonal integral of the literal corrected
kernel of `A_u` has the Seeley expansion with `u`-uniform constants. -/
def UniformKernelSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L) : Prop :=
  ∃ τ > 0, ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
    ‖(∫ x, ((W.plane P x : ℝ) : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t x x
          ∂finiteChartPlaneMeasure P.frames) - seeleyModel P A H W u t‖ ≤ B * Real.sqrt t

theorem resolventTime_eq (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (ED : FrozenEnvelopeData C σ hSmooth L P A' H) {b : ℝ} (hb : ED.b = b) :
    complexFibreFrozenResidualResolventTime C σ hSmooth L P A' H ED =
      min 1 (((4 * Real.pi * b)⁻¹) ^ 2) := by
  rw [complexFibreFrozenResidualResolventTime, hb]

theorem uniform_remainder_of_uniformKernelSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (hK : UniformKernelSeeley P A H W) :
    ∃ τ > 0, ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u| ≤
        B * Real.sqrt t := by
  obtain ⟨τ, hτ, B, hB⟩ := hK
  obtain ⟨Be, hBe, b, hb, hED⟩ := exists_conformalEnvelopeData P A H W
  let τ₀ : ℝ := min 1 (((4 * Real.pi * b)⁻¹) ^ 2)
  have hτ₀ : 0 < τ₀ := lt_min one_pos (by positivity)
  refine ⟨min τ τ₀, lt_min hτ hτ₀, B, fun u hu t ht htτ => ?_⟩
  obtain ⟨ED, -, hEDb⟩ := hED u hu
  have htED : t ≤ complexFibreFrozenResidualResolventTime C σ hSmooth L P
      (W.conformalArea A u) H ED := by
    rw [resolventTime_eq P H _ ED hEDb]
    exact htτ.trans (min_le_right _ _)
  obtain ⟨hs, hhas⟩ := W.spectral_sum_diagonalG P (W.conformalArea A u) H ED ht htED
  have hb' := hB u hu t ht (htτ.trans (min_le_left _ _))
  rw [← hhas.tsum_eq] at hb'
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hb')
  unfold seeleyModel
  rw [Complex.sub_re, Complex.re_tsum hs.of_norm, Complex.sub_re, Complex.add_re,
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  unfold ComplexFibreSmoothWeight.weightedHeat ComplexFibreSmoothWeight.areaCoeff
    ComplexFibreSmoothWeight.constCoeff ComplexFibreSmoothWeight.weightCoeff
  simp only [Complex.re_ofReal_mul]
  congr 1
  rw [div_div]
  ring

/-- `UniformSeeley` from the uniform kernel bound. -/
theorem uniformSeeley_of_uniformKernelSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (hK : UniformKernelSeeley P A H W) : W.UniformSeeley P A H :=
  W.uniformSeeley_of_uniform_remainder P A H (uniform_remainder_of_uniformKernelSeeley P A H W hK)

end ArithCoh.Archimedean.UHG
