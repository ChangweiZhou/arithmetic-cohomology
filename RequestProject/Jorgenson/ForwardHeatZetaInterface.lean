module

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore

public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.NormNum

/-! Narrow source-preserving extraction of the existing scalar heat/zeta interface.
The generic definitions and proofs are unchanged. A distinct namespace avoids
colliding with the existing geometric interface, whose large dependency graph
is deliberately not imported here. No expansion, spectrum or continuation is
postulated for the torus; concrete producers must supply every record field. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*}






theorem SpectralControl.trace_nonneg {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (t : ℝ) : 0 ≤ spectralTrace eigenvalue t :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)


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

/-- Continuation is an explicit further analytic obligation. It refers to
the whole positive spectrum and the actual constant term of the expansion.
Different degrees may have different index types, eigenvalues and data. -/
structure ZetaContinuation {eigenvalue : ι → ℝ} (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) where
  zeta : ℂ → ℂ
  dirichlet_summable : ∀ s : ℂ, 1 < s.re →
    Summable (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s))
  zeta_eq_tsum : ∀ s : ℂ, 1 < s.re →
    zeta s = ∑' i : PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s)
  differentiable_zero : DifferentiableAt ℂ zeta 0
  zero_value : zeta 0 = ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  pole_one : Tendsto (fun s : ℂ => (s-1) * zeta s) (𝓝[≠] 1) (𝓝 (E.leading : ℂ))

end ArithCoh.Jorgenson.ForwardHeatZeta
