module

public import RequestProject.Archimedean.WentworthHaarDeterminantCoefficients
public import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# A convergent small-mass series for an original Haar rank-one presentation

UNCOMPILED CANDIDATE. The series uses the literal original Haar pairings, with
a proved quantitative convergence criterion. Its invariance under the actual
plumbing sewing follows coefficient by coefficient. Independence of arbitrary
rank-one presentations, finite-section comparison, and the physical primed-zeta
jump identification remain separate obligations.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

/-- Presentation-defined determinant series for identity plus the rank-one sum. -/
def haarPresentationDeterminantSeries (u v : ℕ → H) : ℂ :=
  ∑' n, haarDeterminantCoefficient u v n

/-- Absolute convergence over degree under the concrete mass bound below one. -/
theorem haarDeterminantCoefficient_degree_summable_norm (u v : ℕ → H)
    (hm : Summable (fun k => ‖v k‖ * ‖u k‖))
    (hsmall : haarRankOnePresentationMass u v < 1) :
    Summable (fun n => ‖haarDeterminantCoefficient u v n‖) := by
  have hnonneg : 0 ≤ haarRankOnePresentationMass u v :=
    tsum_nonneg (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact (summable_geometric_of_lt_one hnonneg hsmall).of_nonneg_of_le
    (fun _ => norm_nonneg _) (haarDeterminantCoefficient_norm_le u v hm)

/-- The determinant series is within m/(1-m) of one for total mass m<1. -/
theorem haarPresentationDeterminantSeries_sub_one_norm_le (u v : ℕ → H)
    (hm : Summable (fun k => ‖v k‖ * ‖u k‖))
    (hsmall : haarRankOnePresentationMass u v < 1) :
    ‖haarPresentationDeterminantSeries u v - 1‖ ≤
      haarRankOnePresentationMass u v / (1 - haarRankOnePresentationMass u v) := by
  have hs := (haarDeterminantCoefficient_degree_summable_norm u v hm hsmall).of_norm
  have hnonneg : 0 ≤ haarRankOnePresentationMass u v :=
    tsum_nonneg (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold haarPresentationDeterminantSeries
  rw [hs.tsum_eq_zero_add, haarDeterminantCoefficient_zero, add_sub_cancel_left]
  apply tsum_of_norm_bounded
    (show HasSum (fun n : ℕ => haarRankOnePresentationMass u v ^ (n + 1))
      (haarRankOnePresentationMass u v / (1 - haarRankOnePresentationMass u v)) from by
      simpa only [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one hnonneg hsmall).mul_left
          (haarRankOnePresentationMass u v))
  exact fun n => haarDeterminantCoefficient_norm_le u v hm (n + 1)

/-- The original sewing preserves this particular presentation's full series.
The absolute convergence theorem above supplies its small-mass meaning. -/
theorem haarPresentationDeterminantSeries_sewing (phi : Angle) (u v : ℕ → H) :
    haarPresentationDeterminantSeries
      (fun k => angleExchangeHaarIsometry phi (u k))
      (fun k => (angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint (v k)) =
    haarPresentationDeterminantSeries u v := by
  unfold haarPresentationDeterminantSeries
  exact tsum_congr (fun n => haarDeterminantCoefficient_sewing phi u v n)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
