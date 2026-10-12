module

public import RequestProject.Jorgenson.ForwardEllipticFractionalShiftBound
public import RequestProject.Jorgenson.ForwardKroneckerRowContinuity
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Genuine shifted Epstein row: continuity at s=1 via fractional centers

For b>=1, the original m-th Fourier row has transverse scale
  r_m = (m+1)*b >= 1
and a fractional horizontal center
  theta_m = fract(-(m+1)*a) in [0,1).

The preceding source proves the ACTUAL spectral kernel row-minus-
continuum error bound uniformly in every fractional theta:

  |R_m(p)| <= 2 / r_m^(3/2),       p >= 3/4.

Here we prove continuity of the two actual shifted positive-half
lattice sums at p=1, by dominated convergence with exponent 3/4,
and of the continuum integral via the previously constructed
Gamma/Gaussian row input. The uniform p-series estimate then gives
Tannery convergence of the full m-row correction at p=1.

These are actual kernel-defined sums and integrals. Neither the
Kronecker finite part nor the eta value is supplied as a premise.

The next separate original-object cut is identifying the paired
fractional row with the arbitrary shifted Z-index row after floor/
integer reindexing, followed by the Epstein/Fourier Dirichlet
comparison. The b<1 case requires splitting off finitely many
small m before applying the same tail domination.

This module is UNCOMPILED source, not a certified Lean milestone.
No CI or new branch.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker

/-- Original geometric transverse m-frequency, without dropping
the imaginary period b. -/
def originalPositiveFrequencyScale (b : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * b

/-- The actual Fourier shift -m*a reduced to a fractional period.
This is an explicit original-object expression, not arbitrary
sequence of shift parameters. -/
def originalPositiveFrequencyFraction (a : ℝ) (m : ℕ) : ℝ :=
  Int.fract (-(((m + 1 : ℕ) : ℝ) * a))

theorem originalPositiveFrequencyFraction_nonneg (a : ℝ) (m : ℕ) :
    0 ≤ originalPositiveFrequencyFraction a m :=
  Int.fract_nonneg _

theorem originalPositiveFrequencyFraction_le_one (a : ℝ) (m : ℕ) :
    originalPositiveFrequencyFraction a m ≤ 1 :=
  (Int.fract_lt_one _).le

theorem originalPositiveFrequencyScale_one_le
    (b : ℝ) (hb : 1 ≤ b) (m : ℕ) :
    1 ≤ originalPositiveFrequencyScale b m := by
  unfold originalPositiveFrequencyScale
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  calc
    (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := hm
    _ ≤ ((m + 1 : ℕ) : ℝ) * b :=
      (le_mul_iff_one_le_right (by positivity)).mpr hb

/-- Fixed genuine shifted half-lattice is continuous in the
spectral exponent at one. The summable dominating row is the
literal m-scale p=3/4 kernel, and theta is an arbitrary REAL
fractional shift (not just a=0). -/
theorem actualFractionalShiftedHalf_tendsto_one
    (r θ : ℝ) (hr : 1 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Tendsto
      (fun p : ℝ => ∑' n : ℕ,
        actualRealRowKernel r p ((n : ℝ) + θ))
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (∑' n : ℕ,
        actualRealRowKernel r 1 ((n : ℝ) + θ))) := by
  have hbase :=
    actualRealRowKernel_summable r ((3 : ℝ) / 4) hr
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have ha :=
    actualRealRowKernel_antitone r ((3 : ℝ) / 4)
      (lt_of_lt_of_le zero_lt_one hr) (by norm_num)
  have hbound :
      ∀ᶠ p in (𝓝[Ici ((3 : ℝ) / 4)] 1), ∀ n : ℕ,
      ‖actualRealRowKernel r p ((n : ℝ) + θ)‖ ≤
        actualRealRowKernel r ((3 : ℝ) / 4) (n : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with p hp n
    rw [Real.norm_eq_abs,
      abs_of_nonneg (actualRealRowKernel_nonneg r p ((n : ℝ) + θ))]
    have hfirst :=
      actualRealRowKernel_le_fixedExponent r ((n : ℝ) + θ) p hr hp
    have hsecond :
        actualRealRowKernel r ((3 : ℝ) / 4) ((n : ℝ) + θ) ≤
          actualRealRowKernel r ((3 : ℝ) / 4) (n : ℝ) :=
      ha (Set.mem_Ici.mpr (Nat.cast_nonneg n))
        (Set.mem_Ici.mpr
          (add_nonneg (Nat.cast_nonneg n) hθ0))
        (le_add_of_nonneg_right hθ0)
    exact hfirst.trans hsecond
  exact tendsto_tsum_of_dominated_convergence hbase
    (fun n => actualRealRowKernel_tendsto_one r ((n : ℝ) + θ) hr)
    hbound

/-- Continuity of the full two-half-lattice fractional row. -/
theorem actualFractionalShiftedRow_tendsto_one
    (r θ : ℝ) (hr : 1 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Tendsto (fun p : ℝ => actualFractionalShiftedRow r p θ)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (actualFractionalShiftedRow r 1 θ)) := by
  have hcomp0 : 0 ≤ 1-θ := by linarith
  have hcomp1 : 1-θ ≤ 1 := by linarith
  have h1 := actualFractionalShiftedHalf_tendsto_one
    r θ hr hθ0 hθ1
  have h2 := actualFractionalShiftedHalf_tendsto_one
    r (1-θ) hr hcomp0 hcomp1
  simpa only [actualFractionalShiftedRow] using h1.add h2

/-- The original m-th shifted Fourier row-minus-continuum
correction, with its true fractional center. -/
def originalFractionalSpectralRowResidual
    (a b p : ℝ) (m : ℕ) : ℝ :=
  actualFractionalShiftedRow
    (originalPositiveFrequencyScale b m)
    p (originalPositiveFrequencyFraction a m) -
  2 * (∫ x : ℝ in Ioi 0,
    actualRealRowKernel (originalPositiveFrequencyScale b m) p x)

/-- Each original m-th fractional correction is genuinely
continuous at p=1. Both terms are independently constructed. -/
theorem originalFractionalSpectralRowResidual_tendsto_one
    (a b : ℝ) (hb : 1 ≤ b) (m : ℕ) :
    Tendsto (fun p : ℝ => originalFractionalSpectralRowResidual a b p m)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (originalFractionalSpectralRowResidual a b 1 m)) := by
  let r := originalPositiveFrequencyScale b m
  let θ := originalPositiveFrequencyFraction a m
  have hr : 1 ≤ r := originalPositiveFrequencyScale_one_le b hb m
  have hθ0 : 0 ≤ θ := originalPositiveFrequencyFraction_nonneg a m
  have hθ1 : θ ≤ 1 := originalPositiveFrequencyFraction_le_one a m
  have hrow := actualFractionalShiftedRow_tendsto_one
    r θ hr hθ0 hθ1
  have hint := actualRealRowHalfIntegral_tendsto_one r hr
  simpa only [originalFractionalSpectralRowResidual, r, θ] using
    hrow.sub (tendsto_const_nhds.mul hint)

/-- Uniform m^-3/2 majorant, for EVERY p>=3/4 and every
real horizontal modulus a. -/
theorem originalFractionalSpectralRowResidual_majorant
    (a b p : ℝ) (hb : 1 ≤ b) (hp : (3 : ℝ) / 4 ≤ p)
    (m : ℕ) :
    |originalFractionalSpectralRowResidual a b p m| ≤
      2 / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  let r := originalPositiveFrequencyScale b m
  let θ := originalPositiveFrequencyFraction a m
  have hr : 1 ≤ r := originalPositiveFrequencyScale_one_le b hb m
  have hθ0 : 0 ≤ θ := originalPositiveFrequencyFraction_nonneg a m
  have hθ1 : θ ≤ 1 := originalPositiveFrequencyFraction_le_one a m
  have hbound := actualFractionalShiftedRow_uniform_power_majorant
    r p θ hr hp hθ0 hθ1
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmr : ((m + 1 : ℕ) : ℝ) ≤ r := by
    dsimp [r, originalPositiveFrequencyScale]
    exact (le_mul_iff_one_le_right hm).mpr hb
  have hpow : ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      r ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hmr (by norm_num)
  calc
    |originalFractionalSpectralRowResidual a b p m| ≤
        2 / r ^ ((3 : ℝ) / 2) := hbound
    _ ≤ 2 / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : 0 < (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))
          hpow

/-- The genuine arbitrary-horizontal-modulus (b>=1) Epstein
fractional-row remainder, with the paper's TWO signs of m. -/
def originalFractionalSpectralRemainder
    (a b p : ℝ) : ℝ :=
  2 * ∑' m : ℕ, originalFractionalSpectralRowResidual a b p m

/-- Uniform Tannery theorem for the original shifted Epstein
rows. No s=1 limit is assumed for the sum; it is derived from
actual fixed-row continuity and a SINGLE summable majorant. -/
theorem originalFractionalSpectralRemainder_tendsto_one
    (a b : ℝ) (hb : 1 ≤ b) :
    Tendsto (originalFractionalSpectralRemainder a b)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (originalFractionalSpectralRemainder a b 1)) := by
  have hmajor : Summable (fun m : ℕ =>
      2 / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
    convert (actualKronecker_majorant_summable).mul_left (2 : ℝ) using 1
    ext m
    ring
  have hbound :
      ∀ᶠ p in (𝓝[Ici ((3 : ℝ) / 4)] 1), ∀ m : ℕ,
      ‖originalFractionalSpectralRowResidual a b p m‖ ≤
        2 / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    filter_upwards [self_mem_nhdsWithin] with p hp m
    rw [Real.norm_eq_abs]
    exact originalFractionalSpectralRowResidual_majorant a b p hb hp m
  have htsum :
      Tendsto (fun p : ℝ =>
        ∑' m : ℕ, originalFractionalSpectralRowResidual a b p m)
        (𝓝[Ici ((3 : ℝ) / 4)] 1)
        (𝓝 (∑' m : ℕ, originalFractionalSpectralRowResidual a b 1 m)) :=
    tendsto_tsum_of_dominated_convergence hmajor
      (fun m => originalFractionalSpectralRowResidual_tendsto_one a b hb m)
      hbound
  simpa only [originalFractionalSpectralRemainder] using
    (tendsto_const_nhds.mul htsum)

end ArithCoh.Jorgenson.ForwardElliptic
