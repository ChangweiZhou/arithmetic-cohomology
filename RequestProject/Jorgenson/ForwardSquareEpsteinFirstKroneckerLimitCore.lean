module

public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionFinitePart
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Original declarations extracted for a narrow actual-object check. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardKronecker

/-- Actual Epstein zeta **first Kronecker limit** with the expected
paper-compatible square normalization. The proof's only input is
the already constructed original lattice and original row producers. -/
theorem originalSquareEpstein_firstKroneckerLimit :
    Tendsto
      (fun s : ℝ =>
        (originalSquareEpsteinSeries s : ℂ) -
          (Real.pi : ℂ) / ((s : ℂ) - 1))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2 * Real.pi * Real.eulerMascheroniConstant -
        2 * Real.pi * Real.log 2 -
        4 * Real.pi * Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ))) := by
  have hb := squareKroneckerRowExpression_finitePart
  have heq :
      (fun s : ℝ =>
        (originalSquareEpsteinSeries s : ℂ) -
          (Real.pi : ℂ) / ((s : ℂ) - 1)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun s : ℝ => squareKroneckerRowExpression s -
        (Real.pi : ℂ) / ((s : ℂ) - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [originalSquareEpsteinSeries_eq_rowExpression s hs]
  exact hb.congr' heq.symm

end ArithCoh.Jorgenson.ForwardSquareEpstein
