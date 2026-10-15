module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleContinuumGammaCore
public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Actual original zero row and all-positive-period continuum rows attached to Riemann zeta, with exact b scaling. No eta finite part is assumed. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The genuine original zero-m Fourier row is EXACTLY
Mathlib's Riemann zeta at 2s; there is no horizontal a shift
on this single row, unlike every positive-m row. -/
theorem originalGeneralEpstein_zeroRow_eq_zeta
    (s : ℝ) (hs : 1 < s) :
    ((∑' n : ℕ, (1 / (((n : ℝ)+1)^2))^s : ℝ) : ℂ) =
      riemannZeta ((2*s : ℝ) : ℂ) := by
  have h := originalSquareEpstein_zeroRow_eq_zeta s hs
  simpa only [originalSquareEpsteinKernel_zero_row] using h

/-- Exact continuum scaling of EACH original positive-m row,
not an abstract equality of determinant normalizations.
The full real r>0 Gaussian row formula supplies the equality. -/
theorem originalGeneralEpstein_continuumRow_scale
    (b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℕ) :
    2 * (∫ x : ℝ in Ioi 0,
      actualRealRowKernel (((m : ℝ)+1)*b) s x) =
      b^(1-2*s) *
        (2 * (∫ x : ℝ in Ioi 0,
          actualRealRowKernel ((m : ℝ)+1) s x)) := by
  have hm : 0 < (m : ℝ)+1 := by positivity
  have hbig := originalAllScaleHalfIntegral_gammaFactor
    (((m : ℝ)+1)*b) s (mul_pos hm hb) (by linarith : 1/2 < s)
  have hone := originalAllScaleHalfIntegral_gammaFactor
    ((m : ℝ)+1) s hm (by linarith : 1/2 < s)
  rw [hbig,hone,Real.mul_rpow hm.le hb.le]
  ring

/-- All genuine transverse continuum row contributions sum to
the Riemann-zeta(2s-1) factor with the EXACT b^(1-2s)
area scaling and genuine Gamma quotient. -/
theorem originalGeneralEpstein_continuumRows_eq_zeta
    (b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    ((∑' m : ℕ,
      2 * (∫ x : ℝ in Ioi 0,
        actualRealRowKernel (((m : ℝ)+1)*b) s x) : ℝ) : ℂ) =
      ((b^(1-2*s) : ℝ) : ℂ) *
        ((rowGammaFactor s/2 : ℝ) : ℂ) *
          riemannZeta ((2*s-1 : ℝ) : ℂ) := by
  have hrow (m : ℕ) :=
    originalGeneralEpstein_continuumRow_scale b s hb hs m
  calc
    ((∑' m : ℕ,
      2*(∫ x : ℝ in Ioi 0,
        actualRealRowKernel (((m : ℝ)+1)*b) s x) : ℝ) : ℂ) =
      ((b^(1-2*s) : ℝ) : ℂ) *
        (((∑' m : ℕ,
          2*(∫ x : ℝ in Ioi 0,
            actualRealRowKernel ((m : ℝ)+1) s x)) : ℝ) : ℂ) := by
              simp_rw [hrow]
              rw [tsum_mul_left]
              push_cast <;> ring
    _ = _ := by
      rw [originalSquareEpstein_continuumRows_eq_zeta s hs]
      ring

end ArithCoh.Jorgenson.ForwardElliptic
end
