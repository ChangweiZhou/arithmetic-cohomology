module

public import RequestProject.Jorgenson.ForwardActualThetaTransfer
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Jorgenson forward: quantitative normalized theta metric for actual period errors

This closes the forward analytic transfer of the *explicit* period model
into an arbitrary symmetric complex period matrix with three controlled
entrywise errors. Its input is not a theta estimate: that estimate is
constructed from the Fourier--Jacobi theorem and theta-period Lipschitz.

The underlying geometric Fay period expansion and theta-characteristic
identification remain open. All proofs await Lean kernel compilation.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Imaginary determinant of the actual, perturbed period block. -/
def actualPeriodDeterminant (a d κ : ℝ) (EB Ec Ew : ℂ) : ℝ :=
  perturbedImagDeterminant a d κ EB.im Ec.im Ew.im

/-- This is the literal determinant of the imaginary part of the
perturbed matrix; it is not a surrogate independent of the period. -/
theorem actualPeriodDeterminant_eq (B c w EB Ec Ew : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ) :
    actualPeriodDeterminant a d κ EB Ec Ew =
      (B + EB).im * (w + Ew).im - (c + Ec).im ^ 2 := by
  unfold actualPeriodDeterminant perturbedImagDeterminant
  simp only [Complex.add_im, hB, hc, hw]

/-- Actual squared normalized theta norm, using the REAL imaginary
period determinant and the TRUE complex Z x Z theta series. -/
def actualPeriodThetaSquaredNorm (B c w EB Ec Ew : ℂ)
    (a d κ : ℝ) : ℝ :=
  Real.sqrt (actualPeriodDeterminant a d κ EB Ec Ew) *
    ‖∑' p : ℤ × ℤ,
      perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p‖ ^ 2

/-- The only effect of replacing a positive determinant D0 with D
in a squared theta norm is half the real logarithmic ratio. -/
theorem log_metric_determinant_swap (D D0 x : ℝ)
    (hD : 0 < D) (hD0 : 0 < D0) (hx : 0 < x) :
    Real.log (Real.sqrt D * x ^ 2) -
      Real.log (Real.sqrt D0 * x ^ 2) =
        (Real.log D - Real.log D0) / 2 := by
  have hsd : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsd0 : 0 < Real.sqrt D0 := Real.sqrt_pos.mpr hD0
  rw [Real.log_mul hsd.ne' (pow_ne_zero 2 hx.ne'),
      Real.log_mul hsd0.ne' (pow_ne_zero 2 hx.ne'),
      Real.log_sqrt hD.le, Real.log_sqrt hD0.le]
  ring

/-- A genuine theta-metric comparison at the ACTUAL perturbed period.
Every right-hand error originates in either the constructed normal
Fourier--Jacobi remainder, the proved complex theta Lipschitz bound,
or the actual imaginary determinant entries. -/
theorem actualPeriodThetaMetric_log_bound
    (B c w EB Ec Ew : ℂ) (a d κ δ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hperiodSmall : 4 * δ ≤ modelSpectralMargin a d κ)
    (heB : ‖EB‖ ≤ δ) (hec : ‖Ec‖ ≤ δ) (hew : ‖Ew‖ ≤ δ)
    (hz0 : jacobiTheta₂ 0 B ≠ 0)
    (hthetaSmall : 2 * actualThetaTransferRadius a d κ δ ≤
      ‖jacobiTheta₂ 0 B‖)
    (hdetSmall : 2 * periodDeterminantErrorBudget a d κ
      EB.im Ec.im Ew.im ≤ a * κ) :
    |-(Real.log (actualPeriodThetaSquaredNorm B c w EB Ec Ew a d κ)) +
      Real.log (normalizationThetaSquaredNorm B a) + Real.log κ / 2| ≤
      4 * actualThetaTransferRadius a d κ δ / ‖jacobiTheta₂ 0 B‖ +
        periodDeterminantErrorBudget a d κ EB.im Ec.im Ew.im / (a * κ) := by
  let Z : ℂ := ∑' p : ℤ × ℤ,
    perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p
  let x : ℝ := ‖Z‖
  let y : ℝ := ‖jacobiTheta₂ 0 B‖
  let D : ℝ := actualPeriodDeterminant a d κ EB Ec Ew
  let D0 : ℝ := a * κ
  let eps : ℝ := actualThetaTransferRadius a d κ δ
  let eta : ℝ := periodDeterminantErrorBudget a d κ EB.im Ec.im Ew.im / D0
  have htheta := actualTheta_vs_normalization B c w EB Ec Ew a d κ δ
    hB hc hw ha hκ hδ hperiodSmall heB hec hew
  have hnonzero := actualTheta_nonzero_of_budget B c w EB Ec Ew a d κ δ
    hB hc hw ha hκ hδ hperiodSmall heB hec hew hz0 hthetaSmall
  have hx : 0 < x := norm_pos_iff.mpr hnonzero
  have hy : 0 < y := norm_pos_iff.mpr hz0
  have hδr : 0 ≤ eps := actualThetaTransferRadius_nonneg a d κ δ ha hκ hδ
  have hnorm : |x - y| ≤ eps :=
    (abs_norm_sub_norm_le Z (jacobiTheta₂ 0 B)).trans htheta
  have hbase : |-(Real.log (Real.sqrt D0 * x ^ 2)) +
      Real.log (normalizationThetaSquaredNorm B a) + Real.log κ / 2| ≤
      4 * eps / y := by
    simpa only [D0, normalizationThetaSquaredNorm, x, y, eps] using
      (log_theta_scalar_norm_le a κ x y eps ha hκ hy hδr hthetaSmall hnorm)
  have hD : 0 < D :=
    perturbedImagDeterminant_pos_of_budget a d κ EB.im Ec.im Ew.im
      ha hκ hdetSmall
  have hD0 : 0 < D0 := mul_pos ha hκ
  have hdet : |Real.log D - Real.log D0| ≤ 2 * eta := by
    have h := perturbedImagDeterminant_log_error a d κ EB.im Ec.im Ew.im
        ha hκ hdetSmall
    rw [mul_div_assoc] at h
    simpa only [D, D0, eta, actualPeriodDeterminant] using h
  have hhalf : |(Real.log D - Real.log D0) / 2| ≤ eta := by
    calc
      |(Real.log D - Real.log D0) / 2| =
          |Real.log D - Real.log D0| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * eta) / 2 :=
          div_le_div_of_nonneg_right hdet (by norm_num : (0 : ℝ) ≤ 2)
      _ = eta := by ring
  let E : ℝ := -(Real.log (Real.sqrt D0 * x ^ 2)) +
    Real.log (normalizationThetaSquaredNorm B a) + Real.log κ / 2
  have hrewrite : -(Real.log (actualPeriodThetaSquaredNorm B c w EB Ec Ew a d κ)) +
       Real.log (normalizationThetaSquaredNorm B a) + Real.log κ / 2 =
       E - (Real.log D - Real.log D0) / 2 := by
    have heq := log_metric_determinant_swap D D0 x hD hD0 hx
    unfold actualPeriodThetaSquaredNorm
    change -(Real.log (Real.sqrt D * x ^ 2)) +
      Real.log (normalizationThetaSquaredNorm B a) + Real.log κ / 2 = _
    dsimp only [E]
    linarith
  rw [hrewrite]
  calc
    |E - (Real.log D - Real.log D0) / 2| ≤
      |E| + |(Real.log D - Real.log D0) / 2| := abs_sub _ _
    _ ≤ 4 * eps / y + eta := add_le_add hbase hhalf
    _ = 4 * actualThetaTransferRadius a d κ δ / ‖jacobiTheta₂ 0 B‖ +
      periodDeterminantErrorBudget a d κ EB.im Ec.im Ew.im / (a * κ) := rfl

end ArithCoh.Jorgenson.ForwardThetaGaussian
