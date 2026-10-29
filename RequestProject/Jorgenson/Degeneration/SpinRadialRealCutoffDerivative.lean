module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCenteredCutoff
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! A real smooth cutoff has a real actual derivative. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialTestDerivative_real (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ) :
    star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ) := by
  have he : (fun r => star (φ r)) = (fun r => φ r) := by
    funext r
    exact congrArg (fun f : BoundedContinuousFunction ℝ ℂ => f r) hφ
  ext r
  change star (deriv φ r) = deriv φ r
  rw [← deriv.star,he]

end ArithCoh.Jorgenson.Degeneration.Spin
