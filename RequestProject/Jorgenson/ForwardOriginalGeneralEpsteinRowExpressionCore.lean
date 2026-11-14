module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSummabilityCore
public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinZetaRowsCore
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! Exact original definitions and the original full-lattice row-expression receiver.
No eta finite part, analytic continuation, or determinant conclusion is asserted here.
Validation status is recorded in the separate verification receipt. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein

/-- Actual general-elliptic continuum and zeta pole term,
with its area/period dependence kept literal. -/
def originalScaledKroneckerPoleTerm (b s : ℝ) : ℂ :=
  ((b ^ (1 - 2 * s) : ℝ) : ℂ) *
    originalKroneckerZetaPoleTerm s

/-- Its true positive-m TWO-SIDED Fourier remainder now inherits
the independently proved Tannery limit, for every horizontal
modulus a and b>=1. -/
def originalIntegerSpectralRemainder (a b p : ℝ) : ℝ :=
  2 * ∑' m : ℕ, originalIntegerSpectralRowResidual a b p m

/-- Literal full row decomposition using genuine positive-frequency
real Fourier rows and independently normalized Gamma and zeta. -/
def originalGeneralEllipticKroneckerRowExpression
    (a b s : ℝ) : ℂ :=
  2 * riemannZeta ((2*s : ℝ) : ℂ) +
    originalScaledKroneckerPoleTerm b s +
    (originalIntegerSpectralRemainder a b s : ℂ)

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
    unfold originalIntegerSpectralRowResidual originalPositiveFrequencyScale
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hsplit]
  simp_rw [hrow]
  rw [hR.tsum_add hI]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [originalGeneralEpstein_zeroRow_eq_zeta s hs,
    originalGeneralEpstein_continuumRows_eq_zeta b s hb hs]
  unfold originalGeneralEllipticKroneckerRowExpression
    originalScaledKroneckerPoleTerm
    originalKroneckerZetaPoleTerm
    originalIntegerSpectralRemainder
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardElliptic
end
