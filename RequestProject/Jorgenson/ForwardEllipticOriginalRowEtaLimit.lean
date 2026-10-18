module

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

/-- Summability of the ORIGINAL two-sided real integer row for
arbitrary u and r>0, derived from its actual half-lattice
summability plus integer translation by floor u. -/
theorem originalRealIntegerShiftRow_summable_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Summable (fun n : ℤ =>
      actualRealRowKernel r p ((n : ℝ) + u)) := by
  let θ := Int.fract u
  let k := ⌊u⌋
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hpos := actualPositiveShiftedHalf_summable_pos
    r p θ hr hp hθ0
  have hneg0 := actualPositiveShiftedHalf_summable_pos
    r p (1-θ) hr hp (sub_nonneg.mpr (Int.fract_lt_one u).le)
  have hneg : Summable (fun n : ℕ =>
      actualRealRowKernel r p
        (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
    convert hneg0 using 1
    ext n
    exact actualNegativeShiftedHalf_eq_complement r p θ n
  have hfrac : Summable (fun n : ℤ =>
      actualRealRowKernel r p ((n : ℝ) + θ)) :=
    Summable.of_nat_of_neg_add_one hpos hneg
  have hshift : Summable (fun n : ℤ =>
      actualRealRowKernel r p (((n+k : ℤ) : ℝ) + θ)) := by
    exact (Equiv.addRight k).summable_iff.mpr hfrac
  convert hshift using 1
  ext n
  congr 1
  have hfloor := Int.fract_add_floor u
  dsimp [k, θ]
  push_cast
  linarith

/-- The actual reciprocal-quadratic real Fourier coefficient at
spectral exponent ONE is literally the real cast of the COMPLEX
shifted-cotangent series term. -/
theorem actualRealRowKernel_one_eq_shiftedComplex
    (r u : ℝ) (n : ℤ) :
    (actualRealRowKernel r 1 ((n : ℝ) + u) : ℂ) =
      actualShiftedRowKernel u r n := by
  unfold actualRealRowKernel actualShiftedRowKernel
  simp only [Real.rpow_one]
  push_cast
  ring

/-- The complete REAL integer Fourier row at s=1 is exactly
the original paired COMPLEX shifted cotangent row, with the
zero-mode and both signs of the integer index preserved. -/
theorem originalRealIntegerShiftRow_one_cast_eq_cotangent
    (r u : ℝ) (hr : 0 < r) :
    (originalRealIntegerShiftRow r 1 u : ℂ) =
      actualShiftedPairedRow u r := by
  have hreal := originalRealIntegerShiftRow_summable_pos
    r 1 u hr (by norm_num)
  have hcomplex : Summable (actualShiftedRowKernel u r) := by
    have hcast : Summable (fun n : ℤ =>
        (actualRealRowKernel r 1 ((n : ℝ)+u) : ℂ)) :=
      Complex.summable_ofReal.mpr hreal
    convert hcast using 1
    ext n
    exact (actualRealRowKernel_one_eq_shiftedComplex r u n).symm
  have hpositive0 : Summable (fun n : ℕ =>
      actualShiftedRowKernel u r (n : ℤ)) :=
    hcomplex.comp_injective Nat.cast_injective
  have hpositive : Summable (fun n : ℕ =>
      actualShiftedRowKernel u r ((n : ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hpositive0
  have hnegative : Summable (fun n : ℕ =>
      actualShiftedRowKernel u r (-((n : ℤ)+1))) := by
    exact hcomplex.comp_injective (fun x y h => by simpa using h)
  have hsplit := tsum_of_add_one_of_neg_add_one
    (f := actualShiftedRowKernel u r) hpositive hnegative
  calc
    (originalRealIntegerShiftRow r 1 u : ℂ) =
        ∑' n : ℤ, actualShiftedRowKernel u r n := by
          rw [originalRealIntegerShiftRow, Complex.ofReal_tsum]
          apply tsum_congr
          intro n
          exact actualRealRowKernel_one_eq_shiftedComplex r u n
    _ = (∑' n : ℕ, actualShiftedRowKernel u r ((n : ℤ)+1)) +
          actualShiftedRowKernel u r 0 +
          ∑' n : ℕ, actualShiftedRowKernel u r (-((n : ℤ)+1)) := hsplit
    _ = actualShiftedPairedRow u r := by
          unfold actualShiftedPairedRow
          rw [hpositive.tsum_add hnegative]
          ring

/-- The exact continuum integral of the ORIGINAL real kernel
on the positive half-line, valid at ALL positive r, including
small b*m. This is not a normalization field. -/
theorem actualRealRowKernel_one_halfIntegral_pos (r : ℝ)
    (hr : 0 < r) :
    2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x) =
      Real.pi / r := by
  let f := actualRealRowKernel r 1
  have hi : Integrable f :=
    actualRealRowKernel_integrable_pos r 1 hr (by norm_num)
  have hneg :
      (∫ x : ℝ in Iic 0, f x) =
        ∫ x : ℝ in Ioi 0, f x := by
    calc
      _ = ∫ x : ℝ in Ioi 0, f (-x) := by
        have h := (integral_comp_neg_Ioi 0 f).symm
        rwa [neg_zero] at h
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact actualRealRowKernel_even r 1 x
  have hfull := actualRealRowKernel_one_integral_full r hr
  rw [← integral_add_compl (s := Ioi 0) (by simp) hi,
    compl_Ioi, hneg] at hfull
  simpa only [two_mul] using hfull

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
      originalPositiveFrequencyScale, u, neg_mul] using
      originalRealIntegerShiftRow_one_cast_eq_cotangent r u hr
  have hint := actualRealRowKernel_one_halfIntegral_pos r hr
  unfold originalIntegerSpectralRowResidual originalEllipticRowResidual
  change originalRealIntegerShiftRow r 1 u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x) =
    (originalEllipticPositiveRow a b m -
      (Real.pi : ℂ)/(r : ℂ)).re
  rw [← hcot, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.ofReal_re]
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
