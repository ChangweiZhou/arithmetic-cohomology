module

public import RequestProject.Jorgenson.ForwardEllipticOriginalIntegerShift
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Genuine elliptic reciprocal-quadratic rows at ALL positive scales

The old integer Fourier-row Tannery producer assumes r=(m+1)*b >= 1.
That misses small imaginary period b>0. This file removes that
artificial cutoff without weakening the spectral object.

For every r>0 and p>1/2 the actual kernel
  f(r,p,x) = (1/(r^2+x^2))^p
is integrable and has a summable positive-half-lattice. Integrability
comes from the ALREADY CONSTRUCTED Gamma/Gaussian unit integral and the
literal x/r substitution, not a free integrability premise.

On the symmetric real neighborhood 3/4 <= p <= 5/4 of one, the
pointwise comparison
  f(r,p,x) <= f(r,3/4,x)+f(r,5/4,x)
holds regardless of whether r^2+x^2 is above or below one.
Both terms are independently integrable and summable. This supplies
honest dominated convergence in p for the complete shifted half-row
and continuum integral even when r<1.

The integer-lattice reindexing uses genuine negative-successor
frequencies and the existing floor/fract integer translation theorem.
No Epstein Laurent constant, eta value, or zeta derivative is assumed.

Uncompiled proof candidates, 2026-10-12. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- The ORIGINAL real reciprocal-quadratic row is integrable for
every positive scale r, not just r>=1. -/
theorem actualRealRowKernel_integrable_pos
    (r p : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Integrable (actualRealRowKernel r p) := by
  have hunit : Integrable (actualRealRowKernel 1 p) := by
    have h : actualRealRowKernel 1 p = fun x : ℝ => (1 / (1 + x ^ 2)) ^ p := by
      funext x
      unfold actualRealRowKernel
      rw [one_pow]
    rw [h]
    exact reciprocalQuadratic_integrable p hp
  have hscaled : Integrable (fun x : ℝ =>
      actualRealRowKernel 1 p (x / r)) :=
    hunit.comp_div hr.ne'
  have heq :
      actualRealRowKernel r p =
        (fun x : ℝ =>
          r ^ (-2 * p) * actualRealRowKernel 1 p (x / r)) := by
    funext x
    exact actualRealRowKernel_scaling r p x hr
  rw [heq]
  exact hscaled.const_mul _

/-- Monotone tail comparison (local copy of the half-line sum/integral
bound used for the scale-one rows). -/
private theorem allScaleRow_tail_bounds (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f (n + 1 : ℕ)) ∧
      (∑' n : ℕ, f (n + 1 : ℕ)) ≤ ∫ x : ℝ in Ioi 0, f x := by
  have hbound (N : ℕ) :
      (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x : ℝ in Ioi 0, f x := by
    have hfinite : (∑ n ∈ Finset.range N, f (n + 1 : ℕ)) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), f x := by
      simpa only [zero_add] using
        (ha.mono (Icc_subset_Ici_self :
          Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).sum_le_integral
    apply hfinite.trans
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hi
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hn x hx)
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have hs := summable_of_sum_range_le
    (fun n : ℕ => hn (n + 1 : ℕ) (by
      change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)
      positivity)) hbound
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩

/-- Monotone integral-below-sum comparison on the half-line. -/
private theorem allScaleRow_integral_le_sum (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hs : Summable (fun n : ℕ => f n)) :
    (∫ x : ℝ in Ioi 0, f x) ≤ ∑' n : ℕ, f n := by
  have hint := intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop)
  apply le_of_tendsto_of_tendsto' hint hs.hasSum.tendsto_sum_nat
  intro N
  simpa only [zero_add] using
    (ha.mono (Icc_subset_Ici_self :
      Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).integral_le_sum

/-- Genuine half-line summability at arbitrary positive r, obtained
from the monotone-integrable Mathlib comparison. -/
theorem actualRealRowKernel_summable_pos
    (r p : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    Summable (fun n : ℕ => actualRealRowKernel r p (n : ℝ)) := by
  have ha := actualRealRowKernel_antitone r p hr (by linarith : 0 ≤ p)
  exact (summable_nat_add_iff 1).mp (allScaleRow_tail_bounds
    (actualRealRowKernel r p) ha
    (actualRealRowKernel_integrable_pos r p hr hp).integrableOn
    (fun x _ => actualRealRowKernel_nonneg r p x)).1

/-- Any positive real shift of the original integer half-lattice
is summable at every r>0. -/
theorem actualPositiveShiftedHalf_summable_pos
    (r p θ : ℝ) (hr : 0 < r) (hp : 1 / 2 < p)
    (hθ : 0 ≤ θ) :
    Summable (fun n : ℕ =>
      actualRealRowKernel r p ((n : ℝ) + θ)) := by
  have hf := actualRealRowKernel_summable_pos r p hr hp
  have ha := actualRealRowKernel_antitone r p hr (by linarith : 0 ≤ p)
  apply Summable.of_nonneg_of_le
    (fun n : ℕ => actualRealRowKernel_nonneg r p ((n : ℝ) + θ))
    (fun n : ℕ => ha (Set.mem_Ici.mpr (Nat.cast_nonneg n))
      (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ))
      (le_add_of_nonneg_right hθ))
    hf

/-- TRUE all-scale fractional shifted Fourier lattice sandwich:
both tails are literal summable real reciprocal-quadratic rows. -/
theorem actualFractionalShiftedHalf_sandwich_pos
    (r p θ : ℝ) (hr : 0 < r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + 1)) ≤
      (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ∧
    (∑' n : ℕ, actualRealRowKernel r p ((n : ℝ) + θ)) ≤
      (∑' n : ℕ, actualRealRowKernel r p (n : ℝ)) := by
  let f := actualRealRowKernel r p
  have ha : AntitoneOn f (Ici 0) :=
    actualRealRowKernel_antitone r p hr (by linarith)
  have hf : Summable (fun n : ℕ => f (n : ℝ)) :=
    actualRealRowKernel_summable_pos r p hr hp
  have ht : Summable (fun n : ℕ => f ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hf
  have hright (n : ℕ) :
      f ((n : ℝ) + θ) ≤ f (n : ℝ) :=
    ha (Set.mem_Ici.mpr (Nat.cast_nonneg n))
      (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0))
      (by linarith)
  have hleft (n : ℕ) :
      f ((n : ℝ) + 1) ≤ f ((n : ℝ) + θ) :=
    ha (Set.mem_Ici.mpr (add_nonneg (Nat.cast_nonneg n) hθ0))
      (Set.mem_Ici.mpr (by positivity))
      (by linarith)
  have hs : Summable (fun n : ℕ => f ((n : ℝ) + θ)) :=
    actualPositiveShiftedHalf_summable_pos r p θ hr hp hθ0
  exact ⟨Summable.tsum_le_tsum hleft ht hs,
    Summable.tsum_le_tsum hright hs hf⟩

/-- First missing ALL-r spectral bound, independent of a horizontal
elliptic phase or any eta value: the error is at most 2*f(0). -/
theorem actualFractionalShiftedRow_uniform_integral_bound_pos
    (r p θ : ℝ) (hr : 0 < r) (hp : 1 / 2 < p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |actualFractionalShiftedRow r p θ -
        2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
      2 * (1 / r ^ 2) ^ p := by
  let f := actualRealRowKernel r p
  let T : ℝ := ∑' n : ℕ, f ((n : ℝ) + 1)
  let U : ℝ := ∑' n : ℕ, f (n : ℝ)
  let J : ℝ := ∫ x : ℝ in Ioi 0, f x
  let A : ℝ := ∑' n : ℕ, f ((n : ℝ) + θ)
  let B : ℝ := ∑' n : ℕ, f ((n : ℝ) + (1 - θ))
  have ha : AntitoneOn f (Ici 0) :=
    actualRealRowKernel_antitone r p hr (by linarith)
  have hi : IntegrableOn f (Ioi 0) :=
    (actualRealRowKernel_integrable_pos r p hr hp).integrableOn
  have hn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x :=
    fun x hx => actualRealRowKernel_nonneg r p x
  have hs : Summable (fun n : ℕ => f (n : ℝ)) :=
    actualRealRowKernel_summable_pos r p hr hp
  have hTJ : T ≤ J := by
    simpa only [Nat.cast_succ] using (allScaleRow_tail_bounds f ha hi hn).2
  have hJU : J ≤ U := allScaleRow_integral_le_sum f ha hi hs
  have hUT : U = f 0 + T := by
    simpa only [U, T, Nat.cast_zero, Nat.cast_succ] using hs.tsum_eq_zero_add
  obtain ⟨hTA,hAU⟩ :=
    actualFractionalShiftedHalf_sandwich_pos r p θ hr hp hθ0 hθ1
  have hc0 : 0 ≤ 1 - θ := by linarith
  have hc1 : 1 - θ ≤ 1 := by linarith
  obtain ⟨hTB,hBU⟩ :=
    actualFractionalShiftedHalf_sandwich_pos r p (1 - θ)
      hr hp hc0 hc1
  change T ≤ A at hTA
  change A ≤ U at hAU
  change T ≤ B at hTB
  change B ≤ U at hBU
  have hbound : |(A+B)-2*J| ≤ 2*f 0 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h00 : (0 : ℝ) ^ 2 = 0 := by norm_num
  simpa only [actualFractionalShiftedRow, f, A, B, J,
    actualRealRowKernel, h00, add_zero] using hbound

/-- An exponent-band majorant avoiding the false inference
f_(r,p) <= f_(r,3/4) at small r. The SECOND exponent 5/4
is indispensable where the reciprocal base exceeds 1. -/
theorem actualRealRowKernel_twoExponent_majorant
    (r p x : ℝ) (hr : 0 < r)
    (hp0 : (3 : ℝ) / 4 ≤ p) (hp1 : p ≤ (5 : ℝ) / 4) :
    actualRealRowKernel r p x ≤
      actualRealRowKernel r ((3 : ℝ) / 4) x +
      actualRealRowKernel r ((5 : ℝ) / 4) x := by
  let q : ℝ := 1 / (r ^ 2 + x ^ 2)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hb :
      q ^ p ≤ q ^ ((3 : ℝ) / 4) + q ^ ((5 : ℝ) / 4) := by
    rcases le_total q 1 with hle | hge
    · exact (Real.rpow_le_rpow_of_exponent_ge hq hle hp0).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hge hp1).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hq.le _))
  simpa only [actualRealRowKernel, q] using hb

/-- Pointwise continuity in the spectral exponent for every r>0.
The old r>=1 restriction was needed only for its one-exponent
majorant, never for the original continuous kernel. -/
theorem actualRealRowKernel_tendsto_one_pos
    (r x : ℝ) (hr : 0 < r) :
    Tendsto (fun p : ℝ => actualRealRowKernel r p x)
      (𝓝 (1 : ℝ))
      (𝓝 (actualRealRowKernel r 1 x)) := by
  have hq : (1 / (r ^ 2 + x ^ 2) : ℝ) ≠ 0 := by
    positivity
  have hc : ContinuousAt (fun p : ℝ => actualRealRowKernel r p x) 1 := by
    simpa only [actualRealRowKernel] using
      (Real.continuousAt_const_rpow
        (a := 1 / (r ^ 2 + x ^ 2)) (b := 1) hq)
  exact hc.tendsto

/-- Dominated convergence of a full shifted positive half-lattice
at arbitrary r>0. The sum of the two REAL kernels with exponent
3/4 and 5/4 is a genuine summable dominating function. -/
theorem actualFractionalShiftedHalf_tendsto_one_pos
    (r θ : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) :
    Tendsto
      (fun p : ℝ => ∑' n : ℕ,
        actualRealRowKernel r p ((n : ℝ) + θ))
      (𝓝 (1 : ℝ))
      (𝓝 (∑' n : ℕ,
        actualRealRowKernel r 1 ((n : ℝ) + θ))) := by
  have hlo := actualPositiveShiftedHalf_summable_pos
    r ((3 : ℝ) / 4) θ hr (by norm_num) hθ
  have hhi := actualPositiveShiftedHalf_summable_pos
    r ((5 : ℝ) / 4) θ hr (by norm_num) hθ
  have hmajor : Summable (fun n : ℕ =>
      actualRealRowKernel r ((3 : ℝ) / 4) ((n : ℝ) + θ) +
      actualRealRowKernel r ((5 : ℝ) / 4) ((n : ℝ) + θ)) :=
    hlo.add hhi
  have hbound :
      ∀ᶠ p in (𝓝 (1 : ℝ)), ∀ n : ℕ,
      ‖actualRealRowKernel r p ((n : ℝ) + θ)‖ ≤
        actualRealRowKernel r ((3 : ℝ) / 4) ((n : ℝ) + θ) +
        actualRealRowKernel r ((5 : ℝ) / 4) ((n : ℝ) + θ) := by
    filter_upwards [Icc_mem_nhds
      (by norm_num : (3 : ℝ) / 4 < 1)
      (by norm_num : (1 : ℝ) < 5 / 4)] with p hp n
    rw [Real.norm_eq_abs,
      abs_of_nonneg (actualRealRowKernel_nonneg r p _)]
    exact actualRealRowKernel_twoExponent_majorant
      r p ((n : ℝ) + θ) hr hp.1 hp.2
  exact tendsto_tsum_of_dominated_convergence hmajor
    (fun n => actualRealRowKernel_tendsto_one_pos
      r ((n : ℝ) + θ) hr) hbound

/-- Genuine continuum half-line integral continuity at every r>0.
The single-exponent bound is replaced by an integrable two-exponent
majorant, so DCT does not fail when r<1. -/
theorem actualRealRowHalfIntegral_tendsto_one_pos
    (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun p : ℝ => ∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)
      (𝓝 (1 : ℝ))
      (𝓝 (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x)) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hmajor : Integrable
      (fun x : ℝ =>
        actualRealRowKernel r ((3 : ℝ) / 4) x +
        actualRealRowKernel r ((5 : ℝ) / 4) x) ν := by
    exact ((actualRealRowKernel_integrable_pos r (3/4) hr (by norm_num)).add
      (actualRealRowKernel_integrable_pos r (5/4) hr (by norm_num))).integrableOn
  have hmeas :
      ∀ᶠ p in (𝓝 (1 : ℝ)),
        AEStronglyMeasurable (actualRealRowKernel r p) ν := by
    apply Filter.Eventually.of_forall
    intro p
    have hm : Measurable (actualRealRowKernel r p) := by
      unfold actualRealRowKernel
      fun_prop
    exact hm.aestronglyMeasurable
  have hbound :
      ∀ᶠ p in (𝓝 (1 : ℝ)),
        ∀ᵐ x ∂ν, ‖actualRealRowKernel r p x‖ ≤
          actualRealRowKernel r ((3 : ℝ) / 4) x +
          actualRealRowKernel r ((5 : ℝ) / 4) x := by
    filter_upwards [Icc_mem_nhds
      (by norm_num : (3 : ℝ) / 4 < 1)
      (by norm_num : (1 : ℝ) < 5 / 4)] with p hp
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (actualRealRowKernel_nonneg r p x)]
      exact actualRealRowKernel_twoExponent_majorant
        r p x hr hp.1 hp.2)
  have hlim :
      ∀ᵐ x ∂ν,
        Tendsto (fun p : ℝ => actualRealRowKernel r p x)
          (𝓝 (1 : ℝ))
          (𝓝 (actualRealRowKernel r 1 x)) :=
    Filter.Eventually.of_forall
      (fun x => actualRealRowKernel_tendsto_one_pos r x hr)
  exact tendsto_integral_filter_of_dominated_convergence
    (μ := ν)
    (fun x : ℝ =>
      actualRealRowKernel r ((3 : ℝ) / 4) x +
      actualRealRowKernel r ((5 : ℝ) / 4) x)
    hmeas hbound hmajor hlim

/-- The entire actual fractional two-half-lattice row minus its
actual continuum integral is continuous at one for EVERY r>0. -/
theorem actualFractionalShiftedResidual_tendsto_one_pos
    (r θ : ℝ) (hr : 0 < r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Tendsto
      (fun p : ℝ =>
        actualFractionalShiftedRow r p θ -
          2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x))
      (𝓝 (1 : ℝ))
      (𝓝 (actualFractionalShiftedRow r 1 θ -
          2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x))) := by
  have hc0 : 0 ≤ 1-θ := by linarith
  have ht0 := actualFractionalShiftedHalf_tendsto_one_pos r θ hr hθ0
  have ht1 := actualFractionalShiftedHalf_tendsto_one_pos r (1-θ) hr hc0
  have hi := actualRealRowHalfIntegral_tendsto_one_pos r hr
  simpa only [actualFractionalShiftedRow] using
    (ht0.add ht1).sub (tendsto_const_nhds.mul hi)

/-- The true original integer-frequency shifted row equals the
fractional representation at any positive transverse period.
This generalizes the previous b>=1 integer reindexing. -/
theorem originalRealIntegerShiftRow_eq_fract_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    originalRealIntegerShiftRow r p u =
      actualFractionalShiftedRow r p (Int.fract u) := by
  let θ := Int.fract u
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ ≤ 1 := (Int.fract_lt_one _).le
  have hfirst := actualPositiveShiftedHalf_summable_pos
    r p θ hr hp hθ0
  have hsecond := actualPositiveShiftedHalf_summable_pos
    r p (1-θ) hr hp (by linarith)
  have hminus : Summable (fun n : ℕ =>
      actualRealRowKernel r p
        (((-((n : ℤ) + 1) : ℤ) : ℝ) + θ)) := by
    convert hsecond using 1
    ext n
    exact actualNegativeShiftedHalf_eq_complement r p θ n
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => actualRealRowKernel r p ((n : ℝ) + θ))
    hfirst hminus
  have hfrac :
      originalRealIntegerShiftRow r p θ =
        actualFractionalShiftedRow r p θ := by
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
  calc
    originalRealIntegerShiftRow r p u =
        originalRealIntegerShiftRow r p (θ + ((⌊u⌋ : ℤ) : ℝ)) := by
          rw [Int.fract_add_floor]
    _ = originalRealIntegerShiftRow r p θ :=
      originalRealIntegerShiftRow_add_integer r p θ ⌊u⌋
    _ = actualFractionalShiftedRow r p (Int.fract u) := hfrac

/-- A truly general positive-scale estimate for ORIGINAL
Z-Fourier rows, now not restricted to a square or b>=1. -/
theorem originalRealIntegerShiftRow_bound_pos
    (r p u : ℝ) (hr : 0 < r) (hp : 1 / 2 < p) :
    |originalRealIntegerShiftRow r p u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x)| ≤
      2 * (1 / r ^ 2) ^ p := by
  rw [originalRealIntegerShiftRow_eq_fract_pos r p u hr hp]
  exact actualFractionalShiftedRow_uniform_integral_bound_pos
    r p (Int.fract u) hr hp
    (Int.fract_nonneg _) (Int.fract_lt_one _).le

end ArithCoh.Jorgenson.ForwardElliptic
