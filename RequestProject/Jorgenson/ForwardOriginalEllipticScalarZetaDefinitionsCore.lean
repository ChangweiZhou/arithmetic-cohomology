module

public import RequestProject.Jorgenson.ForwardOriginalSpinTwoTermExpansionCore
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Exact existing originalSpinMellinRemainder and originalEllipticScalarZeta.
Each definition retains its own original context and body. This attaches only
the original globally defined raw expression; it proves no convergence,
holomorphy, positive-Dirichlet equality or determinant formula.
 -/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Actual subtracted heat, rather than an arbitrary analytic
function claimed to be the spectral continuation. -/
def originalSpinMellinRemainder (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (s : ℂ) : ℂ :=
  mellin (twoTermHeatRemainder
    (spinHalfIndexEigenvalue a b ε δ)
    (originalSpinTwoTermExpansion a b hb ε δ) 1) s

end ArithCoh.Jorgenson.ForwardFlatTorus
end

@[expose] public noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The scalar regularized zeta is constructed separately from the
actual untwisted half-characteristic zero-mode-containing heat
trace. Its small-time subtraction includes the unique scalar zero
mode, and consequently it has Z(0)=-1, not zero. -/
def originalEllipticScalarZeta (a b : ℝ) (hb : 0 < b)
    (s : ℂ) : ℂ :=
  (s*(originalSpinMellinRemainder a b hb false false s +
      (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1))-1)/
    Complex.Gamma (s+1)

end ArithCoh.Jorgenson.ForwardFlatTorus
end
