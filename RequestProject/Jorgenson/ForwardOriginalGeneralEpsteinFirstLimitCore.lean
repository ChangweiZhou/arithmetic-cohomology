module

public import RequestProject.Jorgenson.ForwardOriginalGeneralRowFinitePartCore
public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore
public import Mathlib.Analysis.Complex.Basic

/-! Original first Kronecker limit of the actual general-period Epstein series from its proved row identity.
Validation is recorded separately. The limit is real s tending to one from above; complex continuation remains separate. -/

@[expose] public noncomputable section

open Set Filter Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Original arbitrary-upper-half-plane FIRST KRONECKER LIMIT,
for the real Dirichlet region s -> 1 from above and the
literal Z² Fourier-period quadratic. The source-level proof
uses only actual predecessors, with no desired limit supplied
as a structure field. This is NOT YET the zeta derivative at zero. -/
theorem originalGeneralEpstein_firstKroneckerLimit
    (a b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        (originalGeneralEpsteinSeries a b s : ℂ) -
          (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2*Real.pi/b) *
        (Real.eulerMascheroniConstant -
          Real.log 2 - Real.log b -
          2*Real.log ‖ModularForm.eta (originalEllipticTau a b)‖)
           : ℝ) : ℂ)) := by
  have hrow :=
    originalGeneralEllipticKroneckerRowExpression_finitePart a b hb
  have heq :
      (fun s : ℝ =>
        (originalGeneralEpsteinSeries a b s : ℂ) -
          (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1))) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ =>
        originalGeneralEllipticKroneckerRowExpression a b s -
          (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [originalGeneralEpsteinSeries_eq_rowExpression a b s hb hs]
  exact hrow.congr' heq.symm

end ArithCoh.Jorgenson.ForwardElliptic
