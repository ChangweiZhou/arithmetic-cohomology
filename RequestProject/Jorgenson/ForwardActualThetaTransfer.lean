module

public import RequestProject.Jorgenson.ForwardThetaPeriodLipschitz
public import RequestProject.Jorgenson.ForwardPlumbingParameter
public import RequestProject.Jorgenson.ForwardFayDeterminant
public import Mathlib.Tactic.Ring

/-!
# Jorgenson forward: transfer a theta estimate to the perturbed period

The source theta is the actual complex two-dimensional Z x Z theta sum.
The conclusion is a bound on that exact theta at a perturbed period,
relative to the lower-genus Jacobi theta. Its sole perturbation inputs
are the three entrywise complex errors, not a theta bound as an axiom.

This is the bridge required to use a geometric Fay period estimate later.
Lean compiler verification remains pending.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Error radius = true Fourier--Jacobi normal tail + proven theta Lipschitz error. -/
def actualThetaTransferRadius (a d κ δ : ℝ) : ℝ :=
  thetaRemainderRadius a κ +
    2 * Real.pi * δ *
      thetaPeriodStabilityConstant (modelSpectralMargin a d κ / 2)

theorem actualThetaTransferRadius_nonneg (a d κ δ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hδ : 0 ≤ δ) :
    0 ≤ actualThetaTransferRadius a d κ δ := by
  have h0 : 0 ≤ thetaRemainderRadius a κ :=
    thetaRemainderRadius_nonneg a κ ha hκ
  have hM : 0 ≤ thetaPeriodStabilityConstant (modelSpectralMargin a d κ / 2) :=
    thetaPeriodStabilityConstant_nonneg _
  have hcoef : 0 ≤ 2 * Real.pi * δ := by positivity
  unfold actualThetaTransferRadius
  exact add_nonneg h0 (mul_nonneg hcoef hM)

/-- The true genus-two theta at a perturbed period differs from the
normalization theta by the sum of two explicit analytic errors.
The first is the Gaussian Fourier--Jacobi tail. The second is the
coercive complex period-variation estimate proved in the previous module. -/
theorem actualTheta_vs_normalization
    (B c w EB Ec Ew : ℂ) (a d κ δ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ)
    (hδ : 0 ≤ δ)
    (hsmall : 4 * δ ≤ modelSpectralMargin a d κ)
    (heB : ‖EB‖ ≤ δ) (hec : ‖Ec‖ ≤ δ) (hew : ‖Ew‖ ≤ δ) :
    ‖(∑' p : ℤ × ℤ,
        perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p) -
        jacobiTheta₂ 0 B‖ ≤ actualThetaTransferRadius a d κ δ := by
  let Zact : ℂ := ∑' p : ℤ × ℤ,
    perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p
  let Zmodel : ℂ := ∑' p : ℤ × ℤ, perturbedThetaSummand B c w p
  let Z0 : ℂ := jacobiTheta₂ 0 B
  have hperiod := (actualThetaPeriod_lipschitz B c w EB Ec Ew a d κ δ
    hB hc hw ha hκ hδ hsmall heB hec hew).2
  have hmodelEq : Zmodel =
      ∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1 := by
    dsimp [Zmodel]
    exact tsum_congr (fun p => perturbedThetaSummand_eq_pinchingTerm B c w p)
  have hmodel : ‖Zmodel - Z0‖ ≤ thetaRemainderRadius a κ := by
    rw [hmodelEq]
    simpa only [Z0, thetaRemainderRadius] using
      (pinchingTheta_sub_normalization_bound B c w a d κ hB hc hw ha hκ)
  have hvariation : ‖Zact - Zmodel‖ ≤
      2 * Real.pi * δ *
        thetaPeriodStabilityConstant (modelSpectralMargin a d κ / 2) := by
    simpa only [Zact, Zmodel] using hperiod
  change ‖Zact - Z0‖ ≤ actualThetaTransferRadius a d κ δ
  calc
    ‖Zact - Z0‖ = ‖(Zact - Zmodel) + (Zmodel - Z0)‖ := by
      congr 1
      abel
    _ ≤ ‖Zact - Zmodel‖ + ‖Zmodel - Z0‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * δ *
        thetaPeriodStabilityConstant (modelSpectralMargin a d κ / 2) +
        thetaRemainderRadius a κ := add_le_add hvariation hmodel
    _ = actualThetaTransferRadius a d κ δ := by
      unfold actualThetaTransferRadius
      ring

/-- Strict nonvanishing of the actual perturbed theta is *deduced*
from the genuine norm estimate and explicit numerical smallness. -/
theorem actualTheta_nonzero_of_budget
    (B c w EB Ec Ew : ℂ) (a d κ δ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ ≤ modelSpectralMargin a d κ)
    (heB : ‖EB‖ ≤ δ) (hec : ‖Ec‖ ≤ δ) (hew : ‖Ew‖ ≤ δ)
    (hz0 : jacobiTheta₂ 0 B ≠ 0)
    (hbudget : 2 * actualThetaTransferRadius a d κ δ ≤ ‖jacobiTheta₂ 0 B‖) :
    (∑' p : ℤ × ℤ,
      perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p) ≠ 0 := by
  let Z : ℂ := ∑' p : ℤ × ℤ,
    perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p
  have hdiff := actualTheta_vs_normalization B c w EB Ec Ew a d κ δ
    hB hc hw ha hκ hδ hsmall heB hec hew
  have hradius := actualThetaTransferRadius_nonneg a d κ δ ha hκ hδ
  have hnorm0 : 0 < ‖jacobiTheta₂ 0 B‖ := norm_pos_iff.mpr hz0
  have hreverse : ‖jacobiTheta₂ 0 B‖ - ‖Z‖ ≤
      actualThetaTransferRadius a d κ δ := by
    have h := norm_sub_norm_le (jacobiTheta₂ 0 B) Z
    have hs : ‖jacobiTheta₂ 0 B - Z‖ = ‖Z - jacobiTheta₂ 0 B‖ := norm_sub_rev ..
    rw [hs] at h
    exact h.trans hdiff
  have hZpos : 0 < ‖Z‖ := by linarith
  exact norm_pos_iff.mp hZpos

end ArithCoh.Jorgenson.ForwardThetaGaussian
