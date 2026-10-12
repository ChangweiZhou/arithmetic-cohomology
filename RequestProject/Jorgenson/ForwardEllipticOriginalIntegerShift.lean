module

public import RequestProject.Jorgenson.ForwardEllipticFractionalShiftContinuity
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# ORIGINAL Z-indexed arbitrary-shift reciprocal-quadratic spectral row

Crucial missing step after the fractional half-lattice estimate:
the scalar Fourier eigenvalues are indexed by n:Z with a center
u=-m*a. It would be invalid to silently replace the genuine
integer-indexed sum with its fractional counterpart.

Here we show that replacement by an ACTUAL equivalence of
infinite sums:

  sum_(n:Z) f(n+u)
    = sum_(n>=0) f(n+fract u) +
      sum_(n>=0) f(n+1-fract u)

for f(x)=(r^2+x^2)^(-p), r>=1, p>1/2.

Proof dependencies are only:
* directly proved summability of the two positive half-lattices,
* actual evenness of the original real spectral kernel,
* Mathlib's Z = Nat union negative-successor pairing,
* integer-translation invariance via Equiv.addRight,
* the true equality floor(u)+fract(u)=u.

This lets the prior shift-UNIFORM p>=3/4 estimate and p->1
Tannery theorem apply to the actual Z Fourier rows, without
postulating an Epstein value or eta normalization.
The b>=1 tail condition persists; the all-b positive case
still requires a finite-prefix/tail argument.

SOURCE-LEVEL CANDIDATE ONLY. No Lean or Lake compilation and no CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker

/-- ACTUAL integer-frequency reciprocal-quadratic row, not a
definition by fractional summation or its eta limit. -/
def originalRealIntegerShiftRow (r p u : ℝ) : ℝ :=
  ∑' n : ℤ, actualRealRowKernel r p ((n : ℝ) + u)

/-- A half-lattice with positive fractional center is summable,
using the genuine unshifted spectral kernel as its majorant. -/
theorem actualPositiveShiftedHalf_summable
    (r p θ : ℝ) (hr : 1 ≤ r) (hp : 1 / 2 < p)
    (hθ : 0 ≤ θ) :
    Summable (fun n : ℕ =>
      actualRealRowKernel r p ((n : ℝ) + θ)) := by
  have ha := actualRealRowKernel_antitone r p
    (lt_of_lt_of_le zero_lt_one hr)
    (by linarith : 0 ≤ p)
  have hf := actualRealRowKernel_summable r p hr hp
  apply Summable.of_nonneg_of_le
    (fun n => actualRealRowKernel_nonneg r p ((n : ℝ) + θ))
    (fun n => by
      apply ha
      · exact Set.mem_Ici.mpr (Nat.cast_nonneg n)
      · exact Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ)
      · exact le_add_of_nonneg_right hθ)
    hf

/-- The true negative integer Fourier modes are the reflected
second positive half-lattice, by EVENNESS of the actual
reciprocal-quadratic kernel (not evenness of shifted f). -/
theorem actualNegativeShiftedHalf_eq_complement
    (r p θ : ℝ) (n : ℕ) :
    actualRealRowKernel r p
      (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ) =
    actualRealRowKernel r p ((n : ℝ) + (1 - θ)) := by
  have hx :
      (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ =
        -((n : ℝ) + (1 - θ)) := by
    push_cast
    ring
  rw [hx]
  exact actualRealRowKernel_even r p _

/-- ACTUAL integer row at a fractional center equals the two
genuine half-lattice tsums. The two summability premises are
independently discharged from kernel monotonicity. -/
theorem originalRealIntegerShiftRow_eq_fractional
    (r p θ : ℝ) (hr : 1 ≤ r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    originalRealIntegerShiftRow r p θ =
      actualFractionalShiftedRow r p θ := by
  have hpos := actualPositiveShiftedHalf_summable r p θ hr hp hθ0
  have hcomp0 : 0 ≤ 1-θ := by linarith
  have hnegComp := actualPositiveShiftedHalf_summable
    r p (1-θ) hr hp hcomp0
  have hneg : Summable (fun n : ℕ =>
      actualRealRowKernel r p
        (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
    have hfun :
        (fun n : ℕ => actualRealRowKernel r p
          (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) =
        (fun n : ℕ => actualRealRowKernel r p
          ((n : ℝ) + (1-θ))) := by
      funext n
      exact actualNegativeShiftedHalf_eq_complement r p θ n
    rw [hfun]
    exact hnegComp
  have hsplit :=
    tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ => actualRealRowKernel r p ((n : ℝ) + θ))
      hpos hneg
  calc
    originalRealIntegerShiftRow r p θ =
        (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) +
        (∑' n : ℕ, actualRealRowKernel r p
          (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
            simpa only [originalRealIntegerShiftRow, Int.cast_natCast]
              using hsplit
    _ = actualFractionalShiftedRow r p θ := by
      unfold actualFractionalShiftedRow
      congr 1
      apply tsum_congr
      intro n
      exact actualNegativeShiftedHalf_eq_complement r p θ n

/-- Integer-periodicity of the literal full Z row: this is a
reindexing via an actual equivalence, so no dubious conditional
rearrangement of a Fourier series is involved. -/
theorem originalRealIntegerShiftRow_add_integer
    (r p u : ℝ) (k : ℤ) :
    originalRealIntegerShiftRow r p (u + (k : ℝ)) =
      originalRealIntegerShiftRow r p u := by
  unfold originalRealIntegerShiftRow
  calc
    (∑' n : ℤ,
       actualRealRowKernel r p ((n : ℝ) + (u + (k : ℝ)))) =
      (∑' n : ℤ,
       actualRealRowKernel r p (((n+k : ℤ) : ℝ) + u)) := by
        apply tsum_congr
        intro n
        congr 1
        push_cast
        ring
    _ = ∑' n : ℤ, actualRealRowKernel r p ((n : ℝ) + u) := by
      simpa only [Equiv.coe_addRight] using
        (Equiv.addRight k).tsum_eq
          (fun n : ℤ => actualRealRowKernel r p ((n : ℝ) + u))

/-- Full original Fourier integer-frequency sum at ARBITRARY
real shift. This closes the exact floor/fract integer
reindexing between the actual Z object and the fractional
half-lattice analytic producer. -/
theorem originalRealIntegerShiftRow_eq_fract
    (r p u : ℝ) (hr : 1 ≤ r) (hp : 1 / 2 < p) :
    originalRealIntegerShiftRow r p u =
      actualFractionalShiftedRow r p (Int.fract u) := by
  calc
    originalRealIntegerShiftRow r p u =
        originalRealIntegerShiftRow r p
          (Int.fract u + ((⌊u⌋ : ℤ) : ℝ)) := by
          rw [Int.fract_add_floor]
    _ = originalRealIntegerShiftRow r p (Int.fract u) :=
      originalRealIntegerShiftRow_add_integer r p (Int.fract u) ⌊u⌋
    _ = actualFractionalShiftedRow r p (Int.fract u) :=
      originalRealIntegerShiftRow_eq_fractional r p (Int.fract u)
        hr hp (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- The UNIFORM bound is now a theorem about the ORIGINAL
Z-indexed real Epstein row, not just its convenient
fractional-coordinate expression. -/
theorem originalRealIntegerShiftRow_uniform_majorant
    (r p u : ℝ) (hr : 1 ≤ r) (hp : (3 : ℝ) / 4 ≤ p) :
    |originalRealIntegerShiftRow r p u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
        2 / r ^ ((3 : ℝ) / 2) := by
  rw [originalRealIntegerShiftRow_eq_fract r p u hr (by linarith)]
  exact actualFractionalShiftedRow_uniform_power_majorant
    r p (Int.fract u) hr hp (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- The same actual m-th Fourier residual using the genuine
Z-index sum, instead of the fractionalized shorthand. -/
def originalIntegerSpectralRowResidual
    (a b p : ℝ) (m : ℕ) : ℝ :=
  originalRealIntegerShiftRow
    (originalPositiveFrequencyScale b m) p
    (-(((m + 1 : ℕ) : ℝ) * a)) -
  2 * (∫ x : ℝ in Ioi 0,
    actualRealRowKernel (originalPositiveFrequencyScale b m) p x)

/-- True original m-row equals its independently constructed
fractional-frequency representative; the integer floor-shift
is fully reindexed, not an axiom or a period-normalization field. -/
theorem originalIntegerSpectralRowResidual_eq_fractional
    (a b p : ℝ) (hb : 1 ≤ b) (hp : 1 / 2 < p) (m : ℕ) :
    originalIntegerSpectralRowResidual a b p m =
      originalFractionalSpectralRowResidual a b p m := by
  rw [originalIntegerSpectralRowResidual,
    originalFractionalSpectralRowResidual,
    originalRealIntegerShiftRow_eq_fract
      (originalPositiveFrequencyScale b m) p
      (-(((m + 1 : ℕ) : ℝ) * a))
      (originalPositiveFrequencyScale_one_le b hb m) hp]
  rfl

/-- Its true positive-m TWO-SIDED Fourier remainder now inherits
the independently proved Tannery limit, for every horizontal
modulus a and b>=1. -/
def originalIntegerSpectralRemainder (a b p : ℝ) : ℝ :=
  2 * ∑' m : ℕ, originalIntegerSpectralRowResidual a b p m

theorem originalIntegerSpectralRemainder_tendsto_one
    (a b : ℝ) (hb : 1 ≤ b) :
    Tendsto (originalIntegerSpectralRemainder a b)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (originalIntegerSpectralRemainder a b 1)) := by
  have hpoint (p : ℝ) (hp : (3 : ℝ) / 4 ≤ p) :
      originalIntegerSpectralRemainder a b p =
        originalFractionalSpectralRemainder a b p := by
    unfold originalIntegerSpectralRemainder
      originalFractionalSpectralRemainder
    congr 1
    apply tsum_congr
    intro m
    exact originalIntegerSpectralRowResidual_eq_fractional
      a b p hb (by linarith) m
  have htarget :
      originalIntegerSpectralRemainder a b 1 =
        originalFractionalSpectralRemainder a b 1 :=
    hpoint 1 (by norm_num)
  rw [htarget]
  have hlim :=
    originalFractionalSpectralRemainder_tendsto_one a b hb
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (hpoint p hp).symm

end ArithCoh.Jorgenson.ForwardElliptic
