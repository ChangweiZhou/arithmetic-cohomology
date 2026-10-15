module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinZetaRowsCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSummable
public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Full ORIGINAL nonrectangular Epstein series = independently evaluated row expression

This is the actual original general-tau first Kronecker limit, for
the independently defined real Z² Epstein Dirichlet sum on s>1.
The paper's eta constant is NOT placed in an analytic record.

Dependencies are now complete at the MATHEMATICAL SOURCE level:
  genuine original quadratic + correct simultaneous parity
  -> unconditional Z² absolute Fubini (not assumed)
  -> actual shifted integer positive-m rows + original m=0 row
  -> actual row-minus-integral remainder (all b>0)
     + Gamma/Gaussian continuum rows
  -> genuine Riemann-zeta(2s) and b^(1-2s)Gamma*zeta(2s-1)
  -> independently evaluated general-tau row finite part
  -> original real first Kronecker limit.

Explicit result, tau=a+i*b, b>0:

 E_tau(s)=sum'_(m,n) [(n-a*m)^2+(b*m)^2]^(-s),
 lim_(s->1+) [E_tau(s) - (pi/b)/(s-1)]
   = (2*pi/b)*(EulerGamma-log 2-log b-2log|eta(tau)|).

No separate-axis parity (FALSE for a != 0) enters the proof.
No special value is assumed. The next independent frontier is the
COMPLEX-s Mellin/Epstein match and genuine zeta determinant at zero,
not the real positive-half-plane Laurent constant.

NO Lean/Lake compilation, CI or new branch. Uncompiled proof candidate.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein

/-- First COMPLETE source-level real half-plane attachment.
This is a proof about the INDEPENDENT ORIGINAL Z² Epstein
Dirichlet sum, not a definition of that sum by the target
Kronecker expression. Absolute Fubini was proved in the
immediately preceding producer. -/
theorem originalGeneralEpsteinSeries_eq_rowExpression
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    (originalGeneralEpsteinSeries a b s : ℂ) =
      originalGeneralEllipticKroneckerRowExpression a b s := by
  have hsplit := originalGeneralEpsteinSeries_row_split a b s hb hs
  have hR := originalGeneralEpstein_residualRows_summable a b s hb hs
  have hI := originalGeneralEpstein_continuumRows_summable b s hb hs
  have hrow (m : ℕ) :
      originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
        (-(((m : ℝ)+1)*a)) =
      originalIntegerSpectralRowResidual a b s m +
        2*(∫ x : ℝ in Ioi 0,
          actualRealRowKernel (((m : ℝ)+1)*b) s x) := by
    unfold originalIntegerSpectralRowResidual
    ring
  rw [hsplit]
  simp_rw [hrow]
  rw [hR.tsum_add hI]
  push_cast
  rw [originalGeneralEpstein_zeroRow_eq_zeta s hs,
    originalGeneralEpstein_continuumRows_eq_zeta b s hb hs]
  unfold originalGeneralEllipticKroneckerRowExpression
    originalScaledKroneckerPoleTerm
    originalKroneckerZetaPoleTerm
    originalIntegerSpectralRemainder
  push_cast
  ring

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
