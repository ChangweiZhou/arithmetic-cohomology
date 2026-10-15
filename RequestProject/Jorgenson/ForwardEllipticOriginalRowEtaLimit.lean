module

public import RequestProject.Jorgenson.ForwardOriginalIntegerRowAtOneCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported Core; remaining original eta declarations and broad imports retain their prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowSummabilityCore

public import RequestProject.Jorgenson.ForwardEllipticAllModuliRowTannery
public import RequestProject.Jorgenson.ForwardEllipticOriginalRowEta
public import RequestProject.Jorgenson.ForwardKroneckerActualRowAtOne
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Actual integer Epstein row at s=1: original cotangent and eta attachment

The all-modulus Tannery theorem concerns the REAL original frequency
sum indexed by Z. The previous nonreal eta producer concerns the
COMPLEX cotangent row paired as n=0 plus ±(n+1). These are independent
definitions. This module identifies them term-by-term at exponent 1,
and derives the exact eta value of the already constructed all-modulus
integer Epstein remainder. No eta value is assumed by a record.

Actual mathematical dependencies:
* positive-scale real kernel summability, including r<1,
* genuine floor/fract translation and positive/negative Z pairing,
* Complex.ofReal_tsum for the true real kernel at exponent 1,
* actual Gaussian/Gamma integral pi/r for any positive r,
* pre-existing shifted cotangent-nome evaluation and new complex
  Lambert/eta product identity.

The full Epstein zeta Laurent finite part and the matched global
Quillen/degeneration theorem remain separate frontiers.

Uncompiled proof candidate only. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Crucial original-object identification: the real integer
Epstein residual from the all-b Tannery source equals the genuine
complex cotangent/eta residual in the ACTUAL m-th Fourier row. -/
theorem originalIntegerSpectralRowResidual_one_eq_ellipticRow
    (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    originalIntegerSpectralRowResidual a b 1 m =
      originalEllipticRowResidual a b m := by
  let r : ℝ := originalPositiveFrequencyScale b m
  let u : ℝ := -(((m+1 : ℕ) : ℝ) * a)
  have hr : 0 < r := by
    unfold r originalPositiveFrequencyScale
    exact mul_pos (by positivity) hb
  have hcot :
      (originalRealIntegerShiftRow r 1 u : ℂ) =
        originalEllipticPositiveRow a b m := by
    simpa only [originalEllipticPositiveRow, r,
      originalPositiveFrequencyScale, u] using
      originalRealIntegerShiftRow_one_cast_eq_cotangent r u hr
  have hint := actualRealRowKernel_one_halfIntegral_pos r hr
  unfold originalIntegerSpectralRowResidual originalEllipticRowResidual
  change originalRealIntegerShiftRow r 1 u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x) =
    (originalEllipticPositiveRow a b m -
      (Real.pi : ℂ)/(r : ℂ)).re
  rw [← hcot, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re]
  linarith

/-- The original b>0 integer-indexed Fourier row remainder at one,
not a separately defined q-series, has the exact Dedekind eta value. -/
theorem originalIntegerSpectralRemainder_one_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalIntegerSpectralRemainder a b 1 =
      -(4 * Real.pi / b) *
        Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3 := by
  calc
    originalIntegerSpectralRemainder a b 1 =
        2 * (∑' m : ℕ, originalEllipticRowResidual a b m) := by
          unfold originalIntegerSpectralRemainder
          congr 1
          apply tsum_congr
          intro m
          exact originalIntegerSpectralRowResidual_one_eq_ellipticRow
            a b hb m
    _ = _ := originalEllipticTwoSidedRowResidual_eq_eta a b hb

/-- MAIN all-period original row endpoint:
the full genuine Z×(positive-m) Fourier remainder converges
at s=1 to the exact eta constant, for ANY a and b>0.
Neither the exponent-1 row nor the limit is postulated. -/
theorem originalIntegerSpectralRemainder_tendsto_eta
    (a b : ℝ) (hb : 0 < b) :
    Tendsto (originalIntegerSpectralRemainder a b)
      (𝓝 (1 : ℝ))
      (𝓝 (-(4 * Real.pi / b) *
        Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3)) := by
  rw [← originalIntegerSpectralRemainder_one_eq_eta a b hb]
  exact originalIntegerSpectralRemainder_tendsto_one_all a b hb

end ArithCoh.Jorgenson.ForwardElliptic
