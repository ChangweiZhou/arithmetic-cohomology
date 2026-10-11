module

public import RequestProject.Archimedean.WentworthReverseAnomaly

set_option autoImplicit false

/-!
# Wentworth W08 — composed reverse critical path

This is a narrow composition theorem, not a new analytic axiom and not an
import of the forward agent's exterior DtN graph machinery.

(5.4) + (5.6) + (5.7) + (5.8) --> Lemma 5.2
Lemma 5.2 + BFK/Prop 2.5 + disk (Wb 28) + Cor 3.6 --> Prop 5.1
Prop 5.1 + Theorem 1.7 + the *independent* (1.1) relation
  --> separating recurrence for the actual genus constant.

The last recurrence and the independent genus-one anchor imply W08
Theorem 1.3 using `coefficient_from_splitting` in the terminal module.

Every analytic step appears as a named hypothesis with its exact exponent
or constant term.  No axiom, sorry, or definition of an "actual" invariant
by the desired final closed form is present.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter
open ArithCoh.Archimedean.Wentworth

/-- The full paper-relative reverse implication through Proposition 5.1
and Lemma 5.2, with no separately assumed anomaly lemma, no assumed
logarithmic exponent cancellation, and no assumed Proposition 5.1 limit.

The remaining premises are strictly earlier primary-source statements:
* normalized genus relation (W08 (1.1));
* delta degeneration (Theorem 1.7);
* asymptotic BFK/Proposition 2.5 log factorization;
* Dirichlet disk constant [Wb (28)];
* normalized jump ratio limit (Corollary 3.6), in logarithmic form;
* four individual Polyakov–Alvarez estimates (5.4), (5.6), (5.7), (5.8).

These are the leaves for subsequent backward development.
-/
theorem separating_recurrence_from_primary_gates
    {α : Type*} (F : Filter α) [NeBot F]
    (ζd : ℝ) (actualC : ℕ → ℝ) (gp gm : ℕ)
    (hgp : 0 < gp) (hgm : 0 < gm)
    (deltaPlus deltaMinus logQPlus logQMinus : ℝ)
    (deltaT logQT L diskLogSq jumpLogRatio anomaly gluingDefect : α → ℝ)
    (curvature gradient geodesic normal : α → ℝ)
    (hPlus : GenusConstantRelation actualC gp deltaPlus logQPlus)
    (hMinus : GenusConstantRelation actualC gm deltaMinus logQMinus)
    (hFamily : ∀ t, GenusConstantRelation actualC (gp + gm)
      (deltaT t) (logQT t))
    (hDelta : Tendsto
      (fun t => deltaT t + deltaPlumbingCoefficient gp gm * L t) F
      (nhds (deltaPlus + deltaMinus)))
    (hGluing : ∀ t,
      logQT t = logQPlus + logQMinus -
        diskLogSq t - jumpLogRatio t + anomaly t + gluingDefect t)
    (hGluingDefect : Tendsto gluingDefect F (nhds 0))
    (hDisk : Tendsto
      (fun t => diskLogSq t + (1 / 3 : ℝ) * L t) F
      (nhds (diskLogConstant ζd)))
    (hJump : Tendsto jumpLogRatio F (nhds (-Real.log 2)))
    (hAnomalySplit : ∀ t,
      anomaly t = curvature t + gradient t + geodesic t + normal t)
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
    actualC (gp + gm) = actualC gp + actualC gm - wC0 ζd := by
  have hA := anomaly_lemma52_from_four_terms F gp gm hgp hgm
    L curvature gradient geodesic normal anomaly
    hAnomalySplit h54 h56 h57 h58
  exact splitting_from_disk_jump_anomaly F ζd actualC gp gm
    deltaPlus deltaMinus logQPlus logQMinus
    deltaT logQT L diskLogSq jumpLogRatio anomaly gluingDefect
    (deltaPlumbingCoefficient gp gm) (logQPlumbingCoefficient gp gm)
    (plumbing_coefficients_cancel gp gm)
    hPlus hMinus hFamily hDelta hGluing hGluingDefect hDisk hJump hA

end ArithCoh.Archimedean.WentworthReverse
