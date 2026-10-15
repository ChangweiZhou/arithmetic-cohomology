import RequestProject.Parshin.AbsoluteBudgetCorestriction.AggregatedCost
import RequestProject.Parshin.AbsoluteBudgetCorestriction.NumberFieldTower
import RequestProject.Parshin.AbsoluteBudgetCorestriction.MainExpressionLog
import RequestProject.Parshin.AbsoluteBudgetCorestriction.HodgeComparison
import RequestProject.Parshin.AbsoluteBudgetCorestriction.SquarePart
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Application
/-- Necessary global arithmetic admission test, composed from separate
Noether/Hodge/boundary/delta realizations and the field-cost account. -/
theorem absolute_admission (W h D delta c H L eh eD ed C3 O2 d E K : ℝ)
    (hN : 12*h=W+D+delta-c) (hh : h=H/3+eh)
    (hD : D=(3/4)*H-L/24+eD) (hd : delta=L/9+ed)
    (herror : 12*eh-4*eD-4*ed+c ≤ E)
    (hfield : (2/3)*C3+O2/24 ≤ d) (happrox : 2*H-K ≤ L) :
    Budget.score (W-3*(D+delta)) d ≤
      (4/9)*H-2*C3-O2/8+(E+(5/18)*K) := by
  apply Budget.exponent_two_gate _ d H L C3 O2 E K ?_ hfield happrox
  have hscore := Budget.ordinary_score W h D delta c hN
  linarith

/-- A containing field is priced by its ACTUAL normalized discriminant.
The local different lower bounds are applied to M once, then the proved
number-field tower monotonicity propagates the cost to K. -/
theorem containing_field_cost (M K : Type*) [Field M] [Field K]
    [NumberField M] [NumberField K] [Algebra M K]
    (C3 O2 : ℝ) (hM : (2/3)*C3+O2/24 ≤ Tower.normalizedDiscriminant M) :
    (2/3)*C3+O2/24 ≤ Tower.normalizedDiscriminant K :=
  hM.trans (Tower.normalized_discriminant_monotone M K)

/-- High square parts and small cubic-inertia support are a necessary joint
condition; no independent upper bound on square parts is assumed. -/
theorem squarepart_admission (S H C3 O2 A2 E eB : ℝ)
    (hS : 0 ≤ S) (hgate : S ≤ (4/9)*H-2*C3-O2/8+E)
    (hsize : 18*H-2*A2-eB ≤ O2) :
    (65/9)*H+8*C3-4*(E+eB/8) ≤ A2 :=
  Budget.necessary_squarepart S H C3 A2 (E+eB/8)
    (Budget.squarepart_score S H C3 O2 A2 E eB hgate hsize) hS
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Application
