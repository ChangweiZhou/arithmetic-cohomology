module

public import RequestProject.Archimedean.WentworthReverseProposition51

set_option autoImplicit false

/-!
# Wentworth W08 Lemma 5.2 — reverse sweep to (5.4), (5.6)–(5.8)

The anomaly is the sum of four *distinct* contributions:
(5.4) curvature, (5.6) bulk-gradient energy, (5.7) geodesic
boundary curvature, and (5.8) outward normal derivative.  The last
one is responsible for the constant -1 and may not be dropped.

This producer formally reduces Lemma 5.2 to the four limit statements,
keeping the geometry that produces them as separate, named inputs.
It does not replace the Arakelov plumbing estimates or invoke an
unproved global bosonization statement.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- The genus in the separating plumbing construction. -/
def genusDenom (gp gm : ℕ) : ℝ := (gp : ℝ) + (gm : ℝ)

/-- W08 Theorem 1.7: deltaT + A_delta log|t| has a finite limit. -/
def deltaPlumbingCoefficient (gp gm : ℕ) : ℝ :=
  4 * ((gp : ℝ) * (gm : ℝ) / genusDenom gp gm)

/-- W08 Proposition 5.1: logQ_T - A_Q log|t| has a finite limit. -/
def logQPlumbingCoefficient (gp gm : ℕ) : ℝ :=
  (2 / 3 : ℝ) * ((gp : ℝ) * (gm : ℝ) / genusDenom gp gm)

/-- Essential cancellation of the logarithmic divergences in (1.1). -/
theorem plumbing_coefficients_cancel (gp gm : ℕ) :
    deltaPlumbingCoefficient gp gm =
      6 * logQPlumbingCoefficient gp gm := by
  unfold deltaPlumbingCoefficient logQPlumbingCoefficient
  ring

/-- Curvature integral, two components, W08 equation (5.4). -/
def anomalyCurvatureCoefficient (gp gm : ℕ) : ℝ :=
  (2 / 3 : ℝ) *
    (((gp : ℝ) - 1) * ((gm : ℝ) / genusDenom gp gm) ^ 2 +
     ((gm : ℝ) - 1) * ((gp : ℝ) / genusDenom gp gm) ^ 2)

/-- Gradient energy, two components, W08 equation (5.6). -/
def anomalyGradientCoefficient (gp gm : ℕ) : ℝ :=
  (1 / 3 : ℝ) *
    (((gp : ℝ) / genusDenom gp gm) ^ 2 +
     ((gm : ℝ) / genusDenom gp gm) ^ 2)

/-- Geodesic curvature term, both boundaries, W08 equation (5.7). -/
def anomalyGeodesicCoefficient (gp gm : ℕ) : ℝ :=
  -(2 / 3 : ℝ) *
    ((gp : ℝ) * (gm : ℝ) /
      (genusDenom gp gm) ^ 2)

/-- Constant from the two outward normal derivative terms (5.8). -/
def anomalyNormalConstant (gp gm : ℕ) : ℝ :=
  -((gm : ℝ) / genusDenom gp gm) -
   ((gp : ℝ) / genusDenom gp gm)

/-- The explicit four-term logarithmic coefficient of the anomaly
is A_Q - 1/3.  This is the coefficient calculation at the heart
of Lemma 5.2, not a premise asserting that result. -/
theorem anomaly_log_coefficient (gp gm : ℕ)
    (hgp : 0 < gp) (hgm : 0 < gm) :
    anomalyCurvatureCoefficient gp gm +
        anomalyGradientCoefficient gp gm +
        anomalyGeodesicCoefficient gp gm =
      logQPlumbingCoefficient gp gm - (1 / 3 : ℝ) := by
  have hg : genusDenom gp gm ≠ 0 := by
    unfold genusDenom
    have h1 : (0 : ℝ) < (gp : ℝ) := Nat.cast_pos.mpr hgp
    have h2 : (0 : ℝ) < (gm : ℝ) := Nat.cast_pos.mpr hgm
    exact ne_of_gt (add_pos h1 h2)
  unfold anomalyCurvatureCoefficient anomalyGradientCoefficient
    anomalyGeodesicCoefficient logQPlumbingCoefficient
  field_simp [hg]
  ring

/-- The two terms (5.8) sum to *exactly* -1, not a negligible
error.  Omitting it changes the final bosonization constant. -/
theorem anomaly_normal_constant (gp gm : ℕ)
    (hgp : 0 < gp) (hgm : 0 < gm) :
    anomalyNormalConstant gp gm = -1 := by
  have hg : genusDenom gp gm ≠ 0 := by
    unfold genusDenom
    have h1 : (0 : ℝ) < (gp : ℝ) := Nat.cast_pos.mpr hgp
    have h2 : (0 : ℝ) < (gm : ℝ) := Nat.cast_pos.mpr hgm
    exact ne_of_gt (add_pos h1 h2)
  unfold anomalyNormalConstant
  field_simp [hg]
  ring

/-- Reverse W08 Lemma 5.2 from precisely the four primary-source
asymptotic contributions.  In particular the outward normal term
converges to the value in (5.8) rather than to zero.

The four hypotheses are the local/geometric integrals to be obtained
from Proposition 4.6, Lemmas 4.9/4.18 and Polyakov–Alvarez (2.4).
-/
theorem anomaly_lemma52_from_four_terms
    {α : Type*} (F : Filter α)
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (L curvature gradient geodesic normal anomaly : α → ℝ)
    (hSplit : ∀ t, anomaly t =
      curvature t + gradient t + geodesic t + normal t)
    (h54 : Tendsto
      (fun t => curvature t - anomalyCurvatureCoefficient gp gm * L t) F
      (nhds 0))
    (h56 : Tendsto
      (fun t => gradient t - anomalyGradientCoefficient gp gm * L t) F
      (nhds 0))
    (h57 : Tendsto
      (fun t => geodesic t - anomalyGeodesicCoefficient gp gm * L t) F
      (nhds 0))
    (h58 : Tendsto normal F (nhds (anomalyNormalConstant gp gm))) :
    Tendsto (fun t => anomaly t -
      (logQPlumbingCoefficient gp gm - (1 / 3 : ℝ)) * L t) F
      (nhds (-1)) := by
  have hSum : Tendsto
      (fun t =>
        ((curvature t - anomalyCurvatureCoefficient gp gm * L t) +
          (gradient t - anomalyGradientCoefficient gp gm * L t) +
          (geodesic t - anomalyGeodesicCoefficient gp gm * L t)) +
        normal t) F
      (nhds ((0 + 0 + 0 : ℝ) + anomalyNormalConstant gp gm)) :=
    ((h54.add h56).add h57).add h58
  have hFunction :
      (fun t : α => anomaly t -
        (logQPlumbingCoefficient gp gm - (1 / 3 : ℝ)) * L t) =
      (fun t : α =>
        ((curvature t - anomalyCurvatureCoefficient gp gm * L t) +
          (gradient t - anomalyGradientCoefficient gp gm * L t) +
          (geodesic t - anomalyGeodesicCoefficient gp gm * L t)) +
        normal t) := by
    funext t
    rw [hSplit t, ← anomaly_log_coefficient gp gm hgp hgm]
    ring
  have hNorm :
      ((0 + 0 + 0 : ℝ) + anomalyNormalConstant gp gm) = -1 := by
    rw [anomaly_normal_constant gp gm hgp hgm]
    norm_num
  rw [← hFunction, hNorm] at hSum
  exact hSum

end ArithCoh.Archimedean.WentworthReverse
