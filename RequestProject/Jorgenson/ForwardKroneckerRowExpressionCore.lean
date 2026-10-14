module

public import RequestProject.Jorgenson.ForwardKroneckerGammaFactor
public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Exact extraction of the existing two literal row-expression definitions.
Public names and bodies are unchanged. The original Laurent-limit facades
retain their old imports; no limit or spectral identification is assumed. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- The actual analytic factor occurring after integration of the
real Epstein row, with the known Riemann-zeta function. -/
def originalKroneckerZetaPoleTerm (s : ℝ) : ℂ :=
  (rowGammaFactor s : ℂ) * riemannZeta ((2 * s - 1 : ℝ) : ℂ)

/-- A genuine explicit analytic expression built from the original
real rows, actual Mathlib Riemann zeta and actual Gamma quotient. -/
def squareKroneckerRowExpression (s : ℝ) : ℂ :=
  2 * riemannZeta ((2 * s : ℝ) : ℂ) +
    originalKroneckerZetaPoleTerm s +
      (actualSquareKroneckerRemainder s : ℂ)

end ArithCoh.Jorgenson.ForwardKronecker
