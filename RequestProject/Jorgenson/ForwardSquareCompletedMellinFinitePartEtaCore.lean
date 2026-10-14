module

public import RequestProject.Jorgenson.ForwardSquareEpsteinFirstKroneckerLimitCore
public import RequestProject.Jorgenson.ForwardSquareMellinScaleDerivativeCore
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Original declarations with recorded local API normalization for the original Mellin finite-part receiver. -/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardThetaGaussian

def originalSquareEpsteinLaurentConstant : ℂ :=
  ((2 * Real.pi * Real.eulerMascheroniConstant -
      2 * Real.pi * Real.log 2 -
      4 * Real.pi * Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ)

/-- Real s approaching one from above also approaches the punctured
complex point one, with no assumption about a holomorphic extension
of the real lattice sum. -/
theorem realAboveOne_to_complexPuncturedOne :
    Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  have hto : Tendsto (fun s : ℝ => (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hne : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hs)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun s : ℝ => (s : ℂ)) hto hne

/-- Gamma-pi scale evaluated on the real right-hand germ. -/
theorem squareMellinScale_real_tendsto_one :
    Tendsto (fun s : ℝ => squareMellinScale (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (squareMellinScale 1)) :=
  squareMellinScale_hasDerivAt_one.continuousAt.tendsto.comp
    (realAboveOne_to_complexPuncturedOne.mono_right nhdsWithin_le_nhds)

/-- The honest divided difference of G=pi^(-s)Gamma(s), not a
postulated coefficient, tends to its actual complex derivative. -/
theorem squareMellinScale_realSlope_tendsto_one :
    Tendsto (fun s : ℝ =>
      (squareMellinScale (s : ℂ) - squareMellinScale 1) /
        ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-(Complex.log (Real.pi : ℂ) +
          (Real.eulerMascheroniConstant : ℂ)) / (Real.pi : ℂ))) := by
  have h := squareMellinScale_hasDerivAt_one.tendsto_slope.comp
    realAboveOne_to_complexPuncturedOne
  have he : slope squareMellinScale (1 : ℂ) =
      (fun z : ℂ => (squareMellinScale z - squareMellinScale 1) / (z - 1)) := by
    funext z
    exact slope_def_field squareMellinScale 1 z
  rw [he] at h
  simpa only [Function.comp_def] using h

/-- The TRUE completed Mellin finite-part expression splits into
the actual Epstein pole-subtracted remainder and Gamma divided
difference. This is algebraic on the convergent original half-line;
the identity uses G(1)*pi=1 with no artificial regularization. -/
theorem squareCompletedMellin_pole_subtracted_identity
    (s : ℝ) (hs : 1 < s) :
    squareCompletedMellin (s : ℂ) - 1 / ((s : ℂ) - 1) =
      squareMellinScale (s : ℂ) *
        ((originalSquareEpsteinSeries s : ℂ) -
          (Real.pi : ℂ) / ((s : ℂ) - 1)) +
      (Real.pi : ℂ) *
        ((squareMellinScale (s : ℂ) - squareMellinScale 1) /
          ((s : ℂ) - 1)) := by
  have hsne : ((s : ℂ) - 1) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hs) :
      s - (1 : ℝ) ≠ 0)
  have hpine : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [squareCompletedMellin_eq_originalEpstein s hs,
    squareMellinScale_one_eq_inv_pi]
  field_simp [hsne, hpine] <;> ring

/-- Actual right-hand Mellin finite-part limit. The limit on the
left is independently known, from the constructed entire Mellin part;
the right side is computed using the ORIGINAL Epstein first limit. -/
theorem squareCompletedMellin_realFinitePart_tendsto :
    Tendsto (fun s : ℝ =>
      squareCompletedMellin (s : ℂ) - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (squareMellinScale 1 *
          originalSquareEpsteinLaurentConstant +
          (Real.pi : ℂ) *
            (-(Complex.log (Real.pi : ℂ) +
              (Real.eulerMascheroniConstant : ℂ)) / (Real.pi : ℂ)))) := by
  have hE : Tendsto (fun s : ℝ =>
      (originalSquareEpsteinSeries s : ℂ) -
        (Real.pi : ℂ) / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 originalSquareEpsteinLaurentConstant) :=
    originalSquareEpstein_firstKroneckerLimit
  have hG := squareMellinScale_real_tendsto_one
  have hD := squareMellinScale_realSlope_tendsto_one
  have hsum := (hG.mul hE).add
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (Real.pi : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi : ℂ))).mul hD)
  have heq :
      (fun s : ℝ =>
        squareCompletedMellin (s : ℂ) - 1 / ((s : ℂ) - 1)) =ᶠ[
          𝓝[>] (1 : ℝ)]
      (fun s : ℝ =>
        squareMellinScale (s : ℂ) *
          ((originalSquareEpsteinSeries s : ℂ) -
            (Real.pi : ℂ) / ((s : ℂ) - 1)) +
        (Real.pi : ℂ) *
          ((squareMellinScale (s : ℂ) - squareMellinScale 1) /
            ((s : ℂ) - 1))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact squareCompletedMellin_pole_subtracted_identity s hs
  exact hsum.congr' heq.symm

/-- A positive-real logarithm identity; the sign/2pi normalization is
a computed elementary fact rather than part of an eta assumption. -/
theorem squareLogFourPi :
    Complex.log (4 * (Real.pi : ℂ)) =
      (((2 * Real.log 2 + Real.log Real.pi) : ℝ) : ℂ) := by
  have h : Real.log (4 * Real.pi) =
      2 * Real.log 2 + Real.log Real.pi := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have hcast : (4 : ℂ) * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [hcast, ← Complex.ofReal_log (by positivity : 0 ≤ 4 * Real.pi), h]

/-- MAIN actual square completed-Mellin Kronecker value, fully
normalized with Mathlib's original modular eta(i).

The proof compares two LIMITS of the same independently constructed
theta Mellin regular part: the unconditional entire-function
finite-part limit and the original Epstein/Gamma real-right limit.
No value is prescribed by definition and no free constant is assumed. -/
theorem squareCompletedFinitePart_eq_eta :
    squareCompletedFinitePart =
      (Real.eulerMascheroniConstant : ℂ) -
        Complex.log (4 * (Real.pi : ℂ)) -
        4 * ((Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ) := by
  have hfin : Tendsto (fun s : ℝ =>
      squareCompletedMellin (s : ℂ) - 1 / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 squareCompletedFinitePart) := by
    have hright := Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds :
        (𝓝[>] (1 : ℝ)) ≤ 𝓝 (1 : ℝ))
    exact squareCompletedMellin_finite_part.comp hright
  have heq : squareCompletedFinitePart =
      squareMellinScale 1 * originalSquareEpsteinLaurentConstant +
        (Real.pi : ℂ) *
          (-(Complex.log (Real.pi : ℂ) +
            (Real.eulerMascheroniConstant : ℂ)) / (Real.pi : ℂ)) :=
    tendsto_nhds_unique hfin squareCompletedMellin_realFinitePart_tendsto
  rw [heq, squareMellinScale_one_eq_inv_pi, squareLogFourPi]
  have hpine : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.ofReal_log Real.pi_pos.le]
  simp only [originalSquareEpsteinLaurentConstant]
  push_cast <;> field_simp [hpine] <;> ring

end ArithCoh.Jorgenson.ForwardSquareEpstein
