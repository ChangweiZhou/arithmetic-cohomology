module

public import RequestProject.Jorgenson.ForwardKroneckerActualRowDomination

/-! Literal original Z-indexed shifted reciprocal-quadratic row. Definition only; no convergence or eta value is assumed. -/

@[expose] public noncomputable section

open scoped BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- ACTUAL integer-frequency reciprocal-quadratic row, not a
definition by fractional summation or its eta limit. -/
def originalRealIntegerShiftRow (r p u : ℝ) : ℝ :=
  ∑' n : ℤ, actualRealRowKernel r p ((n : ℝ) + u)

end ArithCoh.Jorgenson.ForwardElliptic
end
