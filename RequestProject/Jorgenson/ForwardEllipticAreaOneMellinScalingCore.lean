module

public import RequestProject.Jorgenson.ForwardHeatPositiveFunctionIdentityCore
public import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellinCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Original raw positive heat / auxiliary-theta Mellin time scaling.
The time dilation is exactly 4*pi/b, inverse to raw heat time b*t/(4*pi).
The completed Lambda is meromorphic; its HasMellin is used only on Re(s)>1.
No raw zeta, Epstein series, near-zero identity or eta determinant is identified here.
The historical area-one name denotes an auxiliary analytic normalization only. -/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The ACTUAL positive geometric Fourier heat has precisely the
original area-one theta with temperature factor 4*pi/b. -/
theorem originalScalarPositiveHeat_eq_areaTheta
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    positiveHeatFunction (spinHalfIndexEigenvalue a b false false) t =
      originalAreaOneEpsteinThetaComplex a b (4*Real.pi*t/b) - 1 := by
  let S := originalSpinSpectralControl a b hb false false
  have htime : 0 < 4*Real.pi*t/b := by positivity
  have hscale : b*(4*Real.pi*t/b)/(4*Real.pi)=t := by
    field_simp [hb.ne',Real.pi_ne_zero] <;> ring
  have htheta := originalAreaOneEpsteinTheta_sub_one_eq_positiveHeat
    a b (4*Real.pi*t/b) hb htime
  rw [hscale] at htheta
  have hheat := S.positiveHeatFunction_eq ht
  calc
    positiveHeatFunction (spinHalfIndexEigenvalue a b false false) t =
        ((∑' k : PositiveIndex
          (spinHalfIndexEigenvalue a b false false),
          Real.exp (-t*
            spinHalfIndexEigenvalue a b false false k.val)) : ℝ) :=
      hheat
    _ = originalAreaOneEpsteinThetaComplex a b (4*Real.pi*t/b)-1 := by
      rw [← htheta]
      simp [originalAreaOneEpsteinThetaComplex]

/-- Genuine Mellin scaling, with the exact positive time dilation:
the ORIGINAL RAW Euclidean heat uses t; the normalized theta uses
u=(4*pi/b)*t. Their Mellin factors are NOT interchangeable. -/
theorem originalScalarPositiveHeat_mellin_eq_completed
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    mellin (positiveHeatFunction
      (spinHalfIndexEigenvalue a b false false)) s =
      (((4*Real.pi/b : ℝ) : ℂ)^(-s)) *
        originalAreaOneCompletedMellin a b hb s := by
  let α : ℝ := 4*Real.pi/b
  have hα : 0 < α := by dsimp [α]; positivity
  have heq :
      mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b false false)) s =
        mellin (fun t : ℝ =>
          (fun u : ℝ => originalAreaOneEpsteinThetaComplex a b u-1) (α*t)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hscale : α*t = 4*Real.pi*t/b := by
      dsimp [α]
      ring
    have hheat := originalScalarPositiveHeat_eq_areaTheta a b t hb ht
    rw [← hscale] at hheat
    exact congrArg (fun z : ℂ => (t : ℂ) ^ (s - 1) • z) hheat
  rw [heq, mellin_comp_mul_left
    (fun u : ℝ => originalAreaOneEpsteinThetaComplex a b u - 1)
    s (a := α) hα,
    (originalAreaOneCompletedMellin_hasMellin a b hb hs).2] <;>
    simp only [α, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, smul_eq_mul]

end ArithCoh.Jorgenson.ForwardElliptic
