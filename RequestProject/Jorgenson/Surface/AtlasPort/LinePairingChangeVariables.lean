module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartComplexJacobian
public import RequestProject.Jorgenson.Surface.AtlasPort.LineEnergyChangeVariables
public import RequestProject.Jorgenson.Surface.AtlasPort.LineMetricPairing

/-! New original-chart pairing transport, 2026-10-10; fresh Lean required.
The original line and dbar coefficients give mixed Hermitian densities.
Their actual Jacobian law and complex-valued change of variables are proved,
including an arbitrary receiving-chart scalar weight. No pairing transport
or integral equality is supplied as a hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibreLineScalarPairingDensity
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℂ :=
  (A.weight i z * H.weight i z : ℝ) *
    star (complexFibreOriginalLineCoefficient 𝔛 f i z) *
    complexFibreOriginalLineCoefficient 𝔛 g i z

def complexFibreLineDbarPairingDensity
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℂ :=
  (H.weight i z : ℂ) *
    star (complexFibreOriginalLineDbarCoefficient 𝔛 f i z) *
    complexFibreOriginalLineDbarCoefficient 𝔛 g i z

/-- Mixed line densities have the actual area Jacobian, not a guessed measure. -/
theorem complexFibreLineScalarPairingDensity_transition
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineScalarPairingDensity 𝔛 A H f g i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        complexFibreLineScalarPairingDensity 𝔛 A H f g j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hp := complexFibreLineMetricPairing_transition 𝔛 H i j z hz
    (complexFibreOriginalLineCoefficient 𝔛 f j (T z))
    (complexFibreOriginalLineCoefficient 𝔛 g j (T z))
  unfold complexFibreLineScalarPairingDensity
  rw [complexFibreOriginalLineCoefficient_transition 𝔛 f i j hz,
    complexFibreOriginalLineCoefficient_transition 𝔛 g i j hz,
    A.transition i j z hz]
  simp only [complexFibreLineMetricPairing] at hp
  simp only [Complex.ofReal_mul, Complex.star_def]
  calc
    _ = (Complex.normSq (deriv T z) : ℂ) * (A.weight j (T z) : ℂ) *
      ((H.weight i z : ℂ) *
        (starRingEnd ℂ) (complexFibreLineFrameCoefficient 𝔛 i j z *
          complexFibreOriginalLineCoefficient 𝔛 f j (T z)) *
        (complexFibreLineFrameCoefficient 𝔛 i j z *
          complexFibreOriginalLineCoefficient 𝔛 g j (T z))) := by ring
    _ = _ := by rw [hp]; ring

/-- The two dbar factors contribute precisely the same real Jacobian. -/
theorem complexFibreLineDbarPairingDensity_transition
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineDbarPairingDensity 𝔛 H f g i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        complexFibreLineDbarPairingDensity 𝔛 H f g j
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hp := complexFibreLineMetricPairing_transition 𝔛 H i j z hz
    (complexFibreOriginalLineDbarCoefficient 𝔛 f j (T z) * star (deriv T z))
    (complexFibreOriginalLineDbarCoefficient 𝔛 g j (T z) * star (deriv T z))
  unfold complexFibreLineDbarPairingDensity
  rw [complexFibreOriginalLineDbarCoefficient_transition 𝔛 f i j hz,
    complexFibreOriginalLineDbarCoefficient_transition 𝔛 g i j hz]
  change complexFibreLineMetricPairing 𝔛 H i z _ _ = _
  rw [hp]
  simp only [complexFibreLineMetricPairing, Complex.star_def, map_mul, Complex.conj_conj]
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Change of chart for a mixed scalar density with its actual receiving
weight. The weight may later be an original partition coefficient. -/
theorem complexFibreLineScalarPairing_integral_change_chart
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (κ : ℂ → ℂ) :
    (∫ z in s,
      κ (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
      complexFibreLineScalarPairingDensity 𝔛 A H f g i z) =
    ∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s,
      κ z * complexFibreLineScalarPairingDensity 𝔛 A H f g j z := by
  rw [complexFibreFrameTransition_complex_integral_image 𝔛 i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [complexFibreLineScalarPairingDensity_transition 𝔛 A H f g i j (hsub hz)]
  ring

theorem complexFibreLineDbarPairing_integral_change_chart
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : 𝔛.ι) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (κ : ℂ → ℂ) :
    (∫ z in s,
      κ (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
      complexFibreLineDbarPairingDensity 𝔛 H f g i z) =
    ∫ z in ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) '' s,
      κ z * complexFibreLineDbarPairingDensity 𝔛 H f g j z := by
  rw [complexFibreFrameTransition_complex_integral_image 𝔛 i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [complexFibreLineDbarPairingDensity_transition 𝔛 H f g i j (hsub hz)]
  ring

end ArithCoh.Archimedean.AtlasPort