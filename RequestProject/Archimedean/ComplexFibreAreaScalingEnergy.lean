module

public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion

/-! Constant rescaling of the actual area density.

The degree-zero pairing uses the literal density A * H, so replacing A by
c * A multiplies that pairing and squared norm by c. The degree-one Hilbert
space and its pairing use H alone. The coefficient-preserving comparison of
the smooth domains therefore leaves the original dbar image unchanged.

This constructs the geometric energy input. It does not assume or assert a
completed unitary transport, a Laplacian eigenvalue relation, or a metric
anomaly formula. The line metric H and the partition remain fixed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance areaScalingEnergyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- A positive constant multiple of the actual smooth area density, with its
smoothness, positivity and Jacobian transformation law proved directly. -/
def complexFibreSmoothAreaDensityScale
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (c : ℝ) (hc : 0 < c) :
    ComplexFibreSmoothAreaDensity C σ hSmooth L where
  weight := fun i z => c * A.weight i z
  smooth := fun i => contDiffOn_const.mul (A.smooth i)
  positive := fun i z hz => mul_pos hc (A.positive i z hz)
  transition := by
    intro i j z hz
    rw [A.transition i j z hz]
    ring

theorem complexFibreSmoothAreaDensityScale_weight
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (c : ℝ) (hc : 0 < c)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc).weight i z =
      c * A.weight i z := rfl

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

theorem complexFibreLineScalarEnergyDensity_areaScale
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreLineScalarEnergyDensity C σ hSmooth L
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H f i z =
      c * complexFibreLineScalarEnergyDensity C σ hSmooth L A H f i z := by
  exact mul_assoc _ _ _

theorem complexFibreSupportedScalarEnergyDensity_areaScale
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedScalarEnergyDensity C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H f i z =
      c * complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
  unfold complexFibreSupportedScalarEnergyDensity
  rw [complexFibreLineScalarEnergyDensity_areaScale]
  ring

theorem complexFibreIntegratedScalarEnergy_areaScale
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H f =
      c * complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  simp_rw [complexFibreSupportedScalarEnergyDensity_areaScale, integral_const_mul]
  exact (Finset.mul_sum _ _ _).symm

theorem complexFibreSupportedLinePairingDensity_areaScale
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H f g i z =
      (c : ℂ) * complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity,
    complexFibreSmoothAreaDensityScale_weight, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem complexFibreIntegratedLinePairing_areaScale
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H f g =
      (c : ℂ) * complexFibreIntegratedLinePairing C σ hSmooth L P A H f g := by
  unfold complexFibreIntegratedLinePairing
  simp_rw [complexFibreSupportedLinePairingDensity_areaScale, integral_const_mul]
  exact (Finset.mul_sum _ _ _).symm

/-- The same original smooth section, equipped with the rescaled scalar norm.
This comparison is linear; the unitary normalization is a separate step. -/
def complexFibreLineEnergySectionAreaScaleEquiv :
    ComplexFibreLineEnergySection C σ hSmooth L P A H ≃ₗ[ℂ]
      ComplexFibreLineEnergySection C σ hSmooth L P
        (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H :=
  (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).trans
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H).symm

theorem complexFibreLineEnergySectionAreaScaleEquiv_coefficient
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreLineEnergySectionEquiv C σ hSmooth L P
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc) H
      (complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f) =
      complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f := rfl

theorem complexFibreLineEnergySectionAreaScaleEquiv_inner
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ⟪complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f,
      complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc g⟫_ℂ =
      (c : ℂ) * ⟪f, g⟫_ℂ := by
  rw [complexFibreLineEnergySection_inner, complexFibreLineEnergySection_inner,
    complexFibreLineEnergySectionAreaScaleEquiv_coefficient,
    complexFibreLineEnergySectionAreaScaleEquiv_coefficient]
  exact complexFibreIntegratedLinePairing_areaScale C σ hSmooth L P A H c hc _ _

theorem complexFibreLineEnergySectionAreaScaleEquiv_norm_sq
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ‖complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f‖ ^ 2 =
      c * ‖f‖ ^ 2 := by
  rw [complexFibreLineEnergySection_norm_sq, complexFibreLineEnergySection_norm_sq,
    complexFibreLineEnergySectionAreaScaleEquiv_coefficient]
  exact complexFibreIntegratedScalarEnergy_areaScale C σ hSmooth L P A H c hc _

/-- The degree-one carrier and its metric have no area-density argument, so
the original smooth dbar image is literally preserved. -/
theorem complexFibreLineL2SmoothDbar_areaScale
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreLineL2SmoothDbar C σ hSmooth L P H
      (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc)
      (complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f) =
      complexFibreLineL2SmoothDbar C σ hSmooth L P H A f := by
  exact congrArg
    (fun s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ =>
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ s))
    (complexFibreLineEnergySectionAreaScaleEquiv_coefficient C σ hSmooth L P A H c hc f)

/-- In particular, the genuine degree-one form pairing of the two original
dbar images is unchanged under constant area rescaling. -/
theorem complexFibreLineL2SmoothDbar_areaScale_inner
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H
        (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc)
        (complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f),
      complexFibreLineL2SmoothDbar C σ hSmooth L P H
        (complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc)
        (complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc g)⟫_ℂ =
      ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H A f,
        complexFibreLineL2SmoothDbar C σ hSmooth L P H A g⟫_ℂ := by
  rw [complexFibreLineL2SmoothDbar_areaScale, complexFibreLineL2SmoothDbar_areaScale]

end ArithCoh.Archimedean
