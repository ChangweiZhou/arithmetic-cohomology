import RequestProject.Parshin.SwitchLineThickness.Score
import RequestProject.Parshin.MWDivisionFrobenius.SublinearBounds
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Gaps
open Score ArithCoh.Parshin.AbsoluteBudgetCorestriction

/-- Every proposed lower-field account is compatible with arbitrarily
negative retained scores, unless an upper different account is supplied. -/
theorem lower_field_cost_does_not_give_lower_score (H ell E M : ℝ) :
    ∃ T d, T=ordinary H ell 0 0 ∧ 4*H-ell-2*E ≤ 3*d ∧
      Budget.score T d<ell+2*E-M := by
  let q := max M 0+1
  refine ⟨4*H,(4*H-ell-2*E+q)/3,?_,?_,?_⟩
  · unfold ordinary; ring
  · have hh := le_max_right M 0; dsimp [q]; linarith
  · have hh := le_max_left M 0; unfold Budget.score; dsimp [q]; linarith

/-- A quarter split fraction alone does not force negative score. The
large excess here is allowed by the proposed inequality. -/
theorem excess_control_is_needed (H : ℝ) (hH : 0<H) :
    0<bound H 0 H (1/4) 0 0 := by
  unfold bound
  nlinarith

/-- The corrected payoff requires an upper bound on all field cost, as
well as a lower ordinary-score estimate. -/
theorem conditional_payoff (T d H ell E C metricError : ℝ)
    (hT : ordinary H ell 0 0-metricError ≤ T)
    (hd : 3*d ≤ 4*H-ell-2*E+C) :
    ell+2*E-(C+metricError) ≤ Budget.score T d := by
  unfold ordinary Budget.score at *
  linarith

/-- Positive splitting yields linear decay when BOTH proximity and excess
are sublinear. Fixed-place MW control alone is not the excess hypothesis. -/
theorem quarter_decay {X : Type*} (H ell E score : X → ℝ) (K : ℝ)
    (hH : ∀ x, 0 ≤ H x)
    (hell : ArithCoh.Parshin.MWDivisionFrobenius.Error.UpperSmall H ell)
    (hE : ArithCoh.Parshin.MWDivisionFrobenius.Error.UpperSmall H E)
    (hgate : ∀ x, score x ≤ -(2/3)*H x+(13/18)*ell x+2*E x+K) :
    ∀ epsilon : ℝ, 0<epsilon → ∃ C : ℝ, ∀ x,
      score x ≤ (-2/3+epsilon)*H x+C := by
  intro epsilon he
  obtain ⟨C,hC⟩ := hell (epsilon/4) (by positivity)
  obtain ⟨D,hD⟩ := hE (epsilon/4) (by positivity)
  refine ⟨(13/18)*C+2*D+K,fun x => ?_⟩
  have hc := hC x
  have hd := hD x
  have hg := hgate x
  have hh := mul_nonneg he.le (hH x)
  linarith
end ArithCoh.Parshin.SwitchLineThickness.Gaps
