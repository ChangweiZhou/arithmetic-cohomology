module

public import RequestProject.Jorgenson.ForwardOriginalScaledKroneckerPoleFinitePartCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticRemainderEtaCore
public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionFinitePart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Original actual general-period row-expression finite part. Validation is recorded separately.
The original zero-row constant and actual eta-remainder constant cancel; the scaled pole retains log b.
This source asserts no new complex continuation or determinant identity. -/

@[expose] public noncomputable section

open Set Filter Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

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
    exact (Complex.continuous_ofReal.tendsto
      (-(4*Real.pi/b) * Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi^2/3)).comp (hreal.mono_left nhdsWithin_le_nhds)
  have htwo : Tendsto (fun _ : ℝ => (2 : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (2 : ℂ)) := tendsto_const_nhds
  have htotal :=
    ((htwo.mul hzero).add hpole).add hrow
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
  convert htotal using 1
  push_cast
  field_simp [hb.ne'] <;> ring

end ArithCoh.Jorgenson.ForwardElliptic
