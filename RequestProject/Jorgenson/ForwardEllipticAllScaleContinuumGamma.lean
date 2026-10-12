module

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSplit
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring

/-!
# Actual Gamma/Gaussian continuum row for ANY positive elliptic scale

Extend the earlier r>=1 half-line Gamma formula to every r>0.
The original b*m transverse Fourier period may be arbitrarily small,
and the finite-scale restriction is not a mathematical normalization.

Independent inputs: genuine real Gamma/Gaussian full integral
at positive r, its proved evenness, all-scale integrability and
the real-line partition into Ioi 0 and Iic 0. Result:

  2*integral_(0,infty) (r²+x²)^(-s) dx
    = r^(1-2s)*rowGammaFactor(s)/2,  r>0,s>1/2.

This contains the exact continuum subtraction used in both the
general Epstein decomposition and the b-scaled zeta/Gamma pole.
No analytic limit, zeta constant or eta metric is assumed.

Uncompiled Lean source candidate; no Lake/Lean/CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

theorem originalAllScaleHalfIntegral_gammaFactor
    (r s : ℝ) (hr : 0 < r) (hs : 1 / 2 < s) :
    2 * (∫ x : ℝ in Ioi 0,
      actualRealRowKernel r s x) =
      r ^ (1 - 2*s) * (rowGammaFactor s / 2) := by
  let f : ℝ → ℝ := actualRealRowKernel r s
  have hi : Integrable f :=
    actualRealRowKernel_integrable_pos r s hr hs
  have hneg :
      (∫ x : ℝ in Iic 0, f x) =
      ∫ x : ℝ in Ioi 0, f x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, f (-x) :=
        (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact actualRealRowKernel_even r s x
  have hfull := actualRealRowKernel_integral_gammaFactor
    r s hr hs
  rw [← integral_add_compl (s := Ioi 0) (by simp) hi,
    compl_Ioi, hneg] at hfull
  simpa only [two_mul] using hfull

end ArithCoh.Jorgenson.ForwardElliptic
