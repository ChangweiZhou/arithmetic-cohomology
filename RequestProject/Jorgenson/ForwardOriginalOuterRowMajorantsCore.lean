module

public import RequestProject.Jorgenson.ForwardOriginalIntegerRowResidualBoundCore
public import RequestProject.Jorgenson.ForwardOriginalAllScaleContinuumGammaCore
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Actual transverse frequencies and integer-row residuals, with summable residual and continuum majorants. All scale factors are retained; no eta premise is supplied. -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Original geometric transverse m-frequency, without dropping
the imaginary period b. -/
def originalPositiveFrequencyScale (b : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * b

/-- The same actual m-th Fourier residual using the genuine
Z-index sum, instead of the fractionalized shorthand. -/
def originalIntegerSpectralRowResidual
    (a b p : ℝ) (m : ℕ) : ℝ :=
  originalRealIntegerShiftRow
    (originalPositiveFrequencyScale b m) p
    (-(((m + 1 : ℕ) : ℝ) * a)) -
  2 * (∫ x : ℝ in Ioi 0,
    actualRealRowKernel (originalPositiveFrequencyScale b m) p x)

/-- Factor an ACTUAL m*b transverse squared frequency and its
original real exponent, without losing any b^(2s) factor. -/
theorem originalAllScaleReciprocalPower_factor
    (M b s : ℝ) (hM : 0 < M) (hb : 0 < b) :
    (1 / (M*b)^2) ^ s =
      (1 / b^2) ^ s * (1 / M^(2*s)) := by
  have heq : (1 / (M*b)^2 : ℝ) =
      (1 / M^2) * (1 / b^2) := by
    field_simp [hM.ne',hb.ne']
  have hMpow : (1 / M^2) ^ s = 1 / M^(2*s) := by
    calc
      (1 / M^2) ^ s = (M^2)^(-s) := by
        rw [one_div,Real.rpow_neg_eq_inv_rpow]
      _ = M^(-2*s) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]
        congr 1
        ring
      _ = 1 / M^(2*s) := by
        rw [show -2*s = -(2*s) by ring, Real.rpow_neg hM.le]
        simp only [one_div]
  rw [heq, Real.mul_rpow (by positivity) (by positivity), hMpow]
  ring

/-- The ACTUAL shifted original integer row correction is a
summable positive-m family for ANY fixed real s>1 and ANY b>0.
The all-b near-one theorem is stronger in p but not needed here. -/
theorem originalGeneralEpstein_residualRows_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      originalIntegerSpectralRowResidual a b s m) := by
  have hz : 1 < 2*s := by linarith
  have hpseries : Summable (fun m : ℕ =>
      1 / (((m : ℝ)+1)^(2*s))) := by
    have hh := (Real.summable_one_div_nat_add_rpow (1 : ℝ) (2*s)).mpr hz
    convert hh using 1
    ext m
    simp only [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)+1)]
  have hmajor : Summable (fun m : ℕ =>
      (2*(1/b^2)^s) / (((m : ℝ)+1)^(2*s))) := by
    convert hpseries.mul_left (2*(1/b^2)^s) using 1
    ext m
    ring
  have hbnd (m : ℕ) :
      |originalIntegerSpectralRowResidual a b s m| ≤
        (2*(1/b^2)^s) / (((m : ℝ)+1)^(2*s)) := by
    let M : ℝ := (m : ℝ)+1
    let r : ℝ := M*b
    have hM : 0 < M := by dsimp [M]; positivity
    have hr : 0 < r := mul_pos hM hb
    have hbound := originalRealIntegerShiftRow_bound_pos
      r s (-(M*a)) hr (by linarith : 1/2 < s)
    have hf := originalAllScaleReciprocalPower_factor M b s hM hb
    have heq :
        originalIntegerSpectralRowResidual a b s m =
          originalRealIntegerShiftRow r s (-(M*a)) -
            2*(∫ x : ℝ in Ioi 0, actualRealRowKernel r s x) := by
              simp only [originalIntegerSpectralRowResidual, originalPositiveFrequencyScale,
                M, r, Nat.cast_add, Nat.cast_one]
    rw [heq]
    calc
      _ ≤ 2*(1/r^2)^s := hbound
      _ = (2*(1/b^2)^s) / M^(2*s) := by
        rw [show r=M*b by rfl, hf]
        ring
      _ = _ := rfl
  have habs : Summable (fun m : ℕ =>
      |originalIntegerSpectralRowResidual a b s m|) :=
    Summable.of_nonneg_of_le
      (fun m => abs_nonneg _)
      hbnd hmajor
  exact (summable_abs_iff
    (f := fun m : ℕ => originalIntegerSpectralRowResidual a b s m)).mp habs

/-- Genuine transverse continuum integrals have the correct
b^(1-2s) p-series factor for all b>0, s>1. -/
theorem originalGeneralEpstein_continuumRows_summable
    (b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      2*(∫ x : ℝ in Ioi 0,
        actualRealRowKernel (((m : ℝ)+1)*b) s x)) := by
  have hexp : 1 < 2*s-1 := by linarith
  have hbase : Summable (fun m : ℕ =>
      1 / (((m : ℝ)+1)^(2*s-1))) := by
    have hh := (Real.summable_one_div_nat_add_rpow
      (1 : ℝ) (2*s-1)).mpr hexp
    convert hh using 1
    ext m
    simp only [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)+1)]
  let C : ℝ := b^(1-2*s)*(rowGammaFactor s/2)
  have hscaled : Summable (fun m : ℕ =>
      (1 / (((m : ℝ)+1)^(2*s-1)))*C) :=
    hbase.mul_right C
  convert hscaled using 1
  ext m
  have hM : 0 < (m : ℝ)+1 := by positivity
  have hΓ := originalAllScaleHalfIntegral_gammaFactor
    (((m : ℝ)+1)*b) s (mul_pos hM hb) (by linarith : 1/2 < s)
  rw [hΓ, Real.mul_rpow hM.le hb.le]
  have hpow :
      ((m : ℝ)+1)^(1-2*s) =
        1 / (((m : ℝ)+1)^(2*s-1)) := by
    rw [show 1-2*s = -(2*s-1) by ring,
      Real.rpow_neg hM.le]
    simp only [one_div]
  rw [hpow]
  dsimp [C]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
end
