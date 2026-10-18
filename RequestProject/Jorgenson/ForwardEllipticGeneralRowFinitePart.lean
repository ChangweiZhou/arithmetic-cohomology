module

public import RequestProject.Jorgenson.ForwardEllipticScaledGammaPole
public import RequestProject.Jorgenson.ForwardEllipticOriginalRowEtaLimit
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionFinitePart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# General upper-half-plane elliptic Kronecker ROW expression: first finite part

This source combines THREE INDEPENDENT actually constructed
mathematical producers on every tau=a+i*b, b>0:
 (1) the original zero-m Fourier row 2*zeta_R(2s),
 (2) the scaled Gamma/continuum pole
     b^(1-2s)*G(s)*zeta_R(2s-1),
 (3) the original Z-indexed shifted spectral remainder
     2*sum_(m>0) [ sum_(n in Z) f_(mb,s)(n-ma) - integral_R f ].

The first has the genuine zeta(2)=pi^2/6 evaluation;
the second has its TRUE pi/b pole and -log b derivative;
the third has its TRUE nonreal eta limit, including the
constant -pi^2/3 from the eta prefactor.

Adding the three proves, at SOURCE LEVEL, the exact limit
  rowExpression_tau(s) - (pi/b)/(s-1)
   -> (2*pi/b)*(gamma - log 2 - log b - 2*log|eta(tau)|).

The zero row pi^2/3 and eta row -pi^2/3 cancel EXACTLY.
This is still a ROW EXPRESSION, *not yet* an identity to
the independently original Z² Epstein lattice. That
original lattice Fubini/summability/Dirichlet identification
is the next first missing mathematical producer; do not
turn it into a record premise or assert the paper theorem.

No Lean/Lake/CI run. Uncompiled proof candidate, 2026-10-12.
-/

@[expose] public noncomputable section

open Set Filter Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Literal full row decomposition using genuine positive-frequency
real Fourier rows and independently normalized Gamma and zeta. -/
def originalGeneralEllipticKroneckerRowExpression
    (a b s : ℝ) : ℂ :=
  2 * riemannZeta ((2*s : ℝ) : ℂ) +
    originalScaledKroneckerPoleTerm b s +
    (originalIntegerSpectralRemainder a b s : ℂ)

/-- The actual first Kronecker constant of the independently
constructed general-period row expression; no target special
value is supplied as a hypothesis. -/
theorem originalGeneralEllipticKroneckerRowExpression_finitePart
    (a b : ℝ) (hb : 0 < b) :
    Tendsto
      (fun s : ℝ =>
        originalGeneralEllipticKroneckerRowExpression a b s -
          (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((2*Real.pi/b) *
        (Real.eulerMascheroniConstant -
          Real.log 2 - Real.log b -
          2*Real.log ‖ModularForm.eta (originalEllipticTau a b)‖)
           : ℝ) : ℂ)) := by
  have hzero := square_zeta_two_argument_tendsto
  have hpole := originalScaledKroneckerPoleTerm_finitePart b hb
  have hreal := originalIntegerSpectralRemainder_tendsto_eta a b hb
  have hrow : Tendsto
      (fun s : ℝ => (originalIntegerSpectralRemainder a b s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((-(4*Real.pi/b) *
        Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
          Real.pi^2/3 : ℝ)) : ℂ)) := by
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (hreal.mono_left nhdsWithin_le_nhds))
  have htotal :=
    (((tendsto_const_nhds (x := (2 : ℂ))).mul hzero).add hpole).add hrow
  have heq (s : ℝ) :
      originalGeneralEllipticKroneckerRowExpression a b s -
        (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1)) =
      2 * riemannZeta ((2*s : ℝ) : ℂ) +
        (originalScaledKroneckerPoleTerm b s -
          (((Real.pi/b : ℝ) : ℂ) / ((s : ℂ)-1))) +
        (originalIntegerSpectralRemainder a b s : ℂ) := by
    unfold originalGeneralEllipticKroneckerRowExpression
    ring
  simp_rw [heq]
  convert htotal using 2
  push_cast
  field_simp [hb.ne']
  ring

end ArithCoh.Jorgenson.ForwardElliptic
