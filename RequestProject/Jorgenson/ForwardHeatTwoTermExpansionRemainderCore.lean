module

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore

/-! Exact existing TwoTermExpansion record and twoTermHeatRemainder definition.
Their original namespaces, variable contexts, signatures and bodies are retained
in separate noncomputable sections. No remainder-analysis theorem is moved.
 -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*}

/-- The precise remaining two-term expansion obligation. The coefficient
`constantTerm` is the coefficient of t^0, not the coefficient of t^1. -/
structure TwoTermExpansion (eigenvalue : ι → ℝ) where
  leading : ℝ
  constantTerm : ℝ
  exponent : ℝ
  exponent_pos : 0 < exponent
  time : ℝ
  time_pos : 0 < time
  errorConstant : ℝ
  errorConstant_nonneg : 0 ≤ errorConstant
  remainder : ∀ t : ℝ, 0 < t → t ≤ time →
    |spectralTrace eigenvalue t - leading / t - constantTerm| ≤
      errorConstant * t ^ exponent

end ArithCoh.Jorgenson.ForwardHeatZeta
end

@[expose] public noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

def twoTermHeatRemainder (eigenvalue : ι → ℝ) (E : TwoTermExpansion eigenvalue)
    (a : ℝ) (t : ℝ) : ℂ :=
  positiveHeatFunction eigenvalue t - (Ioc 0 a).indicator
    (fun u : ℝ => Complex.ofReal (E.leading / u + E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ))) t

end ArithCoh.Jorgenson.ForwardHeatZeta
end
