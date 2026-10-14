module

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticPoleClearedAnalyticCore
public import Mathlib.Tactic.Ring

/-! Original auxiliary theta self-duality, regular-part functional equation and genuine completed-Mellin finite part. The finite part is an independently constructed regular-part value, with no eta value imposed. -/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- The original normalized theta functional-equation pair is
self-dual: its f/g kernels, 1 pole data and epsilon are identical. -/
theorem originalAreaOneThetaFEPair_symm
    (a b : ℝ) (hb : 0 < b) :
    (originalAreaOneThetaFEPair a b hb).symm =
      originalAreaOneThetaFEPair a b hb := by
  unfold originalAreaOneThetaFEPair WeakFEPair.symm
  congr 1 <;> simp

theorem originalAreaOneCompletedMellin₀_functional_equation
    (a b : ℝ) (hb : 0 < b) (s : ℂ) :
    originalAreaOneCompletedMellin₀ a b hb (1-s) =
      originalAreaOneCompletedMellin₀ a b hb s := by
  have h := (originalAreaOneThetaFEPair a b hb).functional_equation₀ s
  rw [originalAreaOneThetaFEPair_symm a b hb] at h
  simpa only [originalAreaOneThetaFEPair,
    Complex.ofReal_one,one_smul] using h

/-- The ACTUAL finite part is a value of the independently
constructed entire Mellin integral. -/
def originalAreaOneCompletedFinitePart
    (a b : ℝ) (hb : 0 < b) : ℂ :=
  originalAreaOneCompletedMellin₀ a b hb 1 - 1

/-- Genuine analytic finite part, with no input at s=1. -/
theorem originalAreaOneCompletedMellin_finitePart
    (a b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℂ =>
        originalAreaOneCompletedMellin a b hb s - 1/(s-1))
      (𝓝 (1 : ℂ))
      (𝓝 (originalAreaOneCompletedFinitePart a b hb)) := by
  have he (s : ℂ) :
      originalAreaOneCompletedMellin a b hb s - 1/(s-1) =
      originalAreaOneCompletedMellin₀ a b hb s - 1/s := by
    rw [originalAreaOneCompletedMellin_eq_regularPart,
      show (1:ℂ)-s = -(s-1) by ring,div_neg]
    ring
  simp_rw [he]
  simpa [originalAreaOneCompletedFinitePart] using
    (((originalAreaOneCompletedMellin₀_differentiable a b hb).continuous.continuousAt).sub
      ((show ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1
        from continuousAt_const).div continuousAt_id one_ne_zero)).tendsto

end ArithCoh.Jorgenson.ForwardElliptic
end
