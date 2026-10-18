module

public import RequestProject.Jorgenson.ForwardEllipticAllScaleContinuumGamma
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Unconditional summability of the ORIGINAL general-τ Epstein Z² lattice

The previous Jorgenson source isolated a mathematically critical
hypothesis: summability of the literal, nonrectangular, nonseparately
even Fourier Epstein lattice

  E_tau(s) = sum_(m,n in Z, (m,n)!=0)
    [ (n-a*m)^2 + (b*m)^2 ]^(-s), b>0, s>1.

We now derive it rather than using a new assumption:
* each fixed shifted positive-m Z-row is summable from the actual
  all-positive-scale monotone/Gamma majorant;
* its REAL row-minus-continuum correction has the genuine bound
  2*(1/b^2)^s/(m+1)^(2s), a summable p-series;
* its independently constructed continuum term is
  b^(1-2s)*(m+1)^(1-2s)*G(s)/2, also a summable p-series
  because 2s-1>1;
* the m=0 row is the original even Riemann-zeta kernel;
* negative m rows are obtained via the ONLY legitimate
  nonrectangular symmetry (m,n)->(-m,-n), reindexing n via
  Equiv.neg, rather than by assuming evenness in m alone;
* Mathlib's nonnegative product-summability theorem then supplies
  genuine absolute Fubini for the whole original Z² carrier.

No eta value, Laurent constant, analytic continuation or Quillen
metric is a premise. This closes the original-lattice summability
leaf of J07 as an UNCOMPILED proof candidate. The next leaf is
the actual zero/continuum Riemann-zeta identification and the
unconditional Epstein-to-row-expression equality.

No Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The original positive-m Fourier kernel is summable in
the FULL shifted integer index n for b>0 and s>1.
No false n-evenness is required. -/
theorem originalGeneralEpstein_positiveRow_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℕ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
  have hr : 0 < (((m : ℝ)+1)*b) := mul_pos (by positivity) hb
  have h := originalRealIntegerShiftRow_summable_pos
    (((m : ℝ)+1)*b) s (-(((m : ℝ)+1)*a))
    hr (by linarith : 1/2 < s)
  convert h using 1
  ext n
  exact originalGeneralEpsteinKernel_positive_row a b s m n

/-- The original m=0 row is the SAME genuine square zero-row
kernel; its 1D p-series summability has been established earlier. -/
theorem originalGeneralEpstein_zeroRow_summable
    (a b s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℤ => originalGeneralEpsteinKernel a b s (0,n)) := by
  have h := originalSquareEpsteinKernel_row_summable s hs 0
  convert h using 1
  ext n
  simp [originalGeneralEpsteinKernel_zero_row,originalSquareEpsteinKernel]

/-- For negative m, summability comes by genuine simultaneous
negation and n->-n equivalence, not a fictitious m-even kernel. -/
theorem originalGeneralEpstein_negativeRow_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℕ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) := by
  have hp := originalGeneralEpstein_positiveRow_summable
    a b s hb hs m
  have hn := hp.comp_injective (neg_injective : Function.Injective (fun n : ℤ => -n))
  convert hn using 1
  ext n
  have h := originalGeneralEpsteinKernel_simultaneous_even
    a b s ((m : ℤ)+1) (-n)
  simpa using h

/-- EVERY original integer row, including m=0 and both signs of
m, is absolutely summable with its literal n-shift retained. -/
theorem originalGeneralEpstein_allRows_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℤ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (m,n)) := by
  cases m with
  | ofNat m =>
      cases m with
      | zero =>
          exact originalGeneralEpstein_zeroRow_summable a b s hs
      | succ m =>
          simpa only [Int.ofNat_eq_coe, Int.natCast_succ,
            Nat.cast_add, Nat.cast_one] using
            originalGeneralEpstein_positiveRow_summable a b s hb hs m
  | negSucc m =>
      simpa only [Int.negSucc_coe] using
        originalGeneralEpstein_negativeRow_summable a b s hb hs m

/-- Factor an ACTUAL m*b transverse squared frequency and its
original real exponent, without losing any b^(2s) factor. -/
theorem originalAllScaleReciprocalPower_factor
    (M b s : ℝ) (hM : 0 < M) (hb : 0 < b) :
    (1 / (M*b)^2) ^ s =
      (1 / b^2) ^ s * (1 / M^(2*s)) := by
  have heq : (1 / (M*b)^2 : ℝ) =
      (1 / M^2) * (1 / b^2) := by
    field_simp [hM.ne',hb.ne']
    ring
  have hMpow : (1 / M^2) ^ s = 1 / M^(2*s) := by
    calc
      (1 / M^2) ^ s = (M^2)^(-s) := by
        rw [one_div,Real.rpow_neg_eq_inv_rpow]
      _ = M^(-2*s) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]
        congr 1
        ring
      _ = 1 / M^(2*s) := by
        rw [Real.rpow_neg hM.le]
        rfl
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
            2*(∫ x : ℝ in Ioi 0, actualRealRowKernel r s x) := rfl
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
  simpa only [Real.norm_eq_abs] using habs.of_norm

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
    rfl
  rw [hpow]
  dsimp [C]
  ring

/-- Summability of the actual **positive m** full integer rows
comes from a REAL correction plus an independently summable
Gamma/Gaussian continuum term, not from an assumed Epstein sum. -/
theorem originalGeneralEpstein_positiveOuter_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
  have hR := originalGeneralEpstein_residualRows_summable a b s hb hs
  have hI := originalGeneralEpstein_continuumRows_summable b s hb hs
  have hadd := hR.add hI
  convert hadd using 1
  ext m
  have hrow :
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) =
      originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
        (-(((m : ℝ)+1)*a)) := by
    unfold originalRealIntegerShiftRow
    apply tsum_congr
    intro n
    exact originalGeneralEpsteinKernel_positive_row a b s m n
  rw [hrow]
  unfold originalIntegerSpectralRowResidual
  ring

/-- Negative m rows produce the SAME outer sums after the
simultaneous (m,n)->(-m,-n) symmetry and integer n reindexing. -/
theorem originalGeneralEpstein_negativeOuter_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) := by
  have hpos := originalGeneralEpstein_positiveOuter_summable a b s hb hs
  have heq (m : ℕ) :
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) =
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
    calc
      _ = ∑' n : ℤ,
          originalGeneralEpsteinKernel a b s (((m : ℤ)+1),-n) := by
            apply tsum_congr
            intro n
            simpa using (originalGeneralEpsteinKernel_simultaneous_even
              a b s ((m : ℤ)+1) (-n))
      _ = _ := (Equiv.neg ℤ).tsum_eq _
  simpa only [heq] using hpos

/-- **Unconditional absolute Fubini** for the ORIGINAL non-square
Epstein Z² kernel, no summability, eta or Laurent input supplied
by the caller beyond the natural b>0 and s>1 parameters.
Both signs of the transverse frequency retain the correct
simultaneous parity rather than separate-axis evenness. -/
theorem originalGeneralEpsteinKernel_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (originalGeneralEpsteinKernel a b s) := by
  have hpos := originalGeneralEpstein_positiveOuter_summable a b s hb hs
  have hneg := originalGeneralEpstein_negativeOuter_summable a b s hb hs
  have houter : Summable (fun m : ℤ =>
      ∑' n : ℤ, originalGeneralEpsteinKernel a b s (m,n)) :=
    Summable.of_add_one_of_neg_add_one hpos hneg
  exact (summable_prod_of_nonneg
    (fun p => originalGeneralEpsteinKernel_nonneg a b s p)).mpr
    ⟨originalGeneralEpstein_allRows_summable a b s hb hs, houter⟩

/-- The former conditional original Epstein Z² Fubini split
is now an unconditional mathematical SOURCE theorem for real s>1. -/
theorem originalGeneralEpsteinSeries_row_split
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalGeneralEpsteinSeries a b s =
      2 * (∑' n : ℕ, (1 / (((n : ℝ)+1)^2))^s) +
      2 * (∑' m : ℕ,
        originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
          (-(((m : ℝ)+1)*a))) :=
  originalGeneralEpsteinSeries_row_split_of_summable
    a b s (lt_trans zero_lt_one hs)
    (originalGeneralEpsteinKernel_summable a b s hb hs)

end ArithCoh.Jorgenson.ForwardElliptic
