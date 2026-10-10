module

public import RequestProject.Archimedean.ComplexFibreChartComplexJacobian
public import RequestProject.Archimedean.ComplexFibreLineEnergyChangeVariables
public import RequestProject.Archimedean.ComplexFibreLineMetricPairing

/-! New original-chart pairing transport, 2026-10-10; fresh Lean required.
The original line and dbar coefficients give mixed Hermitian densities.
Their actual Jacobian law and complex-valued change of variables are proved,
including an arbitrary receiving-chart scalar weight. No pairing transport
or integral equality is supplied as a hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance mixedPairingChangeVariablesPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

def complexFibreLineScalarPairingDensity
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  (A.weight i z * H.weight i z : ℝ) *
    star (complexFibreOriginalLineCoefficient C σ hSmooth L f i z) *
    complexFibreOriginalLineCoefficient C σ hSmooth L g i z

def complexFibreLineDbarPairingDensity
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  (H.weight i z : ℂ) *
    star (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z) *
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L g i z

/-- Mixed line densities have the actual area Jacobian, not a guessed measure. -/
theorem complexFibreLineScalarPairingDensity_transition
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineScalarPairingDensity C σ hSmooth L A H f g i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        complexFibreLineScalarPairingDensity C σ hSmooth L A H f g j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hp := complexFibreLineMetricPairing_transition C σ hSmooth L H i j z hz
    (complexFibreOriginalLineCoefficient C σ hSmooth L f j (T z))
    (complexFibreOriginalLineCoefficient C σ hSmooth L g j (T z))
  unfold complexFibreLineScalarPairingDensity
  rw [complexFibreOriginalLineCoefficient_transition C σ hSmooth L f i j hz,
    complexFibreOriginalLineCoefficient_transition C σ hSmooth L g i j hz,
    A.transition i j z hz]
  simp only [complexFibreLineMetricPairing] at hp
  simp only [Complex.ofReal_mul, Complex.star_def]
  calc
    _ = (Complex.normSq (deriv T z) : ℂ) * (A.weight j (T z) : ℂ) *
      ((H.weight i z : ℂ) *
        (starRingEnd ℂ) (complexFibreLineFrameCoefficient C σ hSmooth L i j z *
          complexFibreOriginalLineCoefficient C σ hSmooth L f j (T z)) *
        (complexFibreLineFrameCoefficient C σ hSmooth L i j z *
          complexFibreOriginalLineCoefficient C σ hSmooth L g j (T z))) := by ring
    _ = _ := by rw [hp]; ring

/-- The two dbar factors contribute precisely the same real Jacobian. -/
theorem complexFibreLineDbarPairingDensity_transition
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineDbarPairingDensity C σ hSmooth L H f g i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        complexFibreLineDbarPairingDensity C σ hSmooth L H f g j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hp := complexFibreLineMetricPairing_transition C σ hSmooth L H i j z hz
    (complexFibreOriginalLineDbarCoefficient C σ hSmooth L f j (T z) * star (deriv T z))
    (complexFibreOriginalLineDbarCoefficient C σ hSmooth L g j (T z) * star (deriv T z))
  unfold complexFibreLineDbarPairingDensity
  rw [complexFibreOriginalLineDbarCoefficient_transition C σ hSmooth L f i j hz,
    complexFibreOriginalLineDbarCoefficient_transition C σ hSmooth L g i j hz]
  change complexFibreLineMetricPairing C σ hSmooth L H i z _ _ = _
  rw [hp]
  simp only [complexFibreLineMetricPairing, Complex.star_def, map_mul, Complex.conj_conj]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Change of chart for a mixed scalar density with its actual receiving
weight. The weight may later be an original partition coefficient. -/
theorem complexFibreLineScalarPairing_integral_change_chart
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (κ : ℂ → ℂ) :
    (∫ z in s,
      κ (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      complexFibreLineScalarPairingDensity C σ hSmooth L A H f g i z) =
    ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
      κ z * complexFibreLineScalarPairingDensity C σ hSmooth L A H f g j z := by
  rw [complexFibreFrameTransition_complex_integral_image C σ hSmooth L i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [complexFibreLineScalarPairingDensity_transition C σ hSmooth L A H f g i j (hsub hz)]
  ring

theorem complexFibreLineDbarPairing_integral_change_chart
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (κ : ℂ → ℂ) :
    (∫ z in s,
      κ (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      complexFibreLineDbarPairingDensity C σ hSmooth L H f g i z) =
    ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
      κ z * complexFibreLineDbarPairingDensity C σ hSmooth L H f g j z := by
  rw [complexFibreFrameTransition_complex_integral_image C σ hSmooth L i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [complexFibreLineDbarPairingDensity_transition C σ hSmooth L H f g i j (hsub hz)]
  ring

end ArithCoh.Archimedean
