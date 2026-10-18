module

public import RequestProject.Jorgenson.ForwardActualThetaMetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Forward Jorgenson: the 1/T theta coefficient at the actual perturbed period

This is the intended genus-two analytic consumer of the geometric Fay
period-matrix error bound. Its assumptions concern actual complex
matrix-entry errors and two explicit scalar smallness budgets, not a
presupposed theta asymptotic or the desired log-metric comparison.

The geometric construction of the genuine period family, spin-characteristic
identification, and Lean compilation are still separate obligations.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Literal squared theta norm of the perturbed nonseparating model,
including the actual imaginary determinant rather than the model one. -/
def actualPlumbingThetaSquaredNorm
    (B c w₀ EB Ec Ew : ℂ) (a d k₀ T : ℝ) : ℝ :=
  actualPeriodThetaSquaredNorm B c (normalPeriodModel w₀ T)
    EB Ec Ew a d (schurOffset k₀ T)

/-- The actual nonseparating theta-norm expansion with its first 1/T term.
All errors are numerical functions of the raw period entries. A geometric
Fay expansion later supplies their asymptotic decay in |tau|; it is not
used as an assumption in place of this inequality. -/
theorem actualPlumbingTheta_first_correction
    (B c w₀ EB Ec Ew : ℂ) (a d k₀ T δ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw₀ : w₀.im = a * d ^ 2 + k₀)
    (ha : 0 < a) (hT : 0 < T) (hκ : 0 < schurOffset k₀ T)
    (hδ : 0 ≤ δ)
    (hperiodSmall : 4 * δ ≤ modelSpectralMargin a d (schurOffset k₀ T))
    (heB : ‖EB‖ ≤ δ) (hec : ‖Ec‖ ≤ δ) (hew : ‖Ew‖ ≤ δ)
    (hz0 : jacobiTheta₂ 0 B ≠ 0)
    (hthetaSmall : 2 * actualThetaTransferRadius a d (schurOffset k₀ T) δ ≤
       ‖jacobiTheta₂ 0 B‖)
    (hdetSmall : 2 * periodDeterminantErrorBudget a d (schurOffset k₀ T)
       EB.im Ec.im Ew.im ≤ a * schurOffset k₀ T)
    (hu : |plumbingCorrection k₀ T| ≤ (1 / 2 : ℝ)) :
    |-(Real.log (actualPlumbingThetaSquaredNorm B c w₀ EB Ec Ew a d k₀ T)) +
       Real.log (normalizationThetaSquaredNorm B a) -
       Real.log ((4 * Real.pi) / T) / 2 +
       plumbingCorrection k₀ T / 2| ≤
      4 * actualThetaTransferRadius a d (schurOffset k₀ T) δ /
        ‖jacobiTheta₂ 0 B‖ +
      periodDeterminantErrorBudget a d (schurOffset k₀ T)
        EB.im Ec.im Ew.im / (a * schurOffset k₀ T) +
      (plumbingCorrection k₀ T) ^ 2 := by
  let κ : ℝ := schurOffset k₀ T
  let u : ℝ := plumbingCorrection k₀ T
  let A : ℝ :=
    -(Real.log (actualPlumbingThetaSquaredNorm B c w₀ EB Ec Ew a d k₀ T)) +
      Real.log (normalizationThetaSquaredNorm B a) -
      Real.log ((4 * Real.pi) / T) / 2
  let err : ℝ :=
    4 * actualThetaTransferRadius a d κ δ / ‖jacobiTheta₂ 0 B‖ +
    periodDeterminantErrorBudget a d κ EB.im Ec.im Ew.im / (a * κ)
  have hw : (normalPeriodModel w₀ T).im = a * d ^ 2 + κ := by
    rw [normalPeriodModel_im, hw₀]
    dsimp [κ, schurOffset]
    ring
  have hmetric := actualPeriodThetaMetric_log_bound
    B c (normalPeriodModel w₀ T) EB Ec Ew a d κ δ
    hB hc hw ha (by simpa only [κ] using hκ) hδ
    (by simpa only [κ] using hperiodSmall)
    heB hec hew hz0
    (by simpa only [κ] using hthetaSmall)
    (by simpa only [κ] using hdetSmall)
  have hlog := log_schurOffset_factor k₀ T hT hκ
  have hmetric' : |A + Real.log (1 + u) / 2| ≤ err := by
    rw [hlog, add_div, ← add_assoc, neg_div, ← sub_eq_add_neg] at hmetric
    simpa only [A, u, κ, err, actualPlumbingThetaSquaredNorm] using hmetric
  have hquad := log_one_add_quadratic_bound u (by simpa only [u] using hu)
  have hhalf : |(u - Real.log (1 + u)) / 2| ≤ u ^ 2 := by
    have hn : 0 ≤ (u - Real.log (1 + u)) / 2 :=
      div_nonneg hquad.1 (by norm_num)
    rw [abs_of_nonneg hn]
    linarith [hquad.2]
  change |A + u / 2| ≤ err + u ^ 2
  calc
    |A + u / 2| =
        |(A + Real.log (1 + u) / 2) +
          (u - Real.log (1 + u)) / 2| := by
            congr 1
            ring
    _ ≤ |A + Real.log (1 + u) / 2| +
         |(u - Real.log (1 + u)) / 2| := abs_add_le ..
    _ ≤ err + u ^ 2 := add_le_add hmetric' hhalf

end ArithCoh.Jorgenson.ForwardThetaGaussian
