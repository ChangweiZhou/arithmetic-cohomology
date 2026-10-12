module

public import RequestProject.Jorgenson.ForwardEllipticAllScaleRows
public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Original elliptic Epstein integer-row Tannery for EVERY Im tau > 0

The previous source reached the genuine Z-index Fourier row only under
b >= 1. This file removes that restriction.

For tau=a+i*b with b>0, write M=m+1>=1 and r=M*b. At
3/4 <= p <= 5/4 the *actual* shifted row residual satisfies

  |sum_(n:Z) [(n-M*a)^2+(M*b)^2]^(-p)
      - integral_R [(x)^2+(M*b)^2]^(-p) dx|
    <= 2 * (1/(M*b)^2)^p
    <= C_b/M^(3/2),

  C_b = 2*(1+(1/b^2)^(5/4)).

The bound follows from the ALL-SCALE real shift estimate, with the
two exponent comparisons done separately for the integer index M
and for the fixed period b. It holds for arbitrarily small b>0:
no silent assumption M*b>=1 is used.

Actual single-row continuity at p=1 is inherited from the TWO-
EXPONENT dominated-convergence proof. A genuine summable p-series
majorant then gives an all-b Tannery theorem about the ORIGINAL
integer Fourier Epstein remainder, for every real horizontal a.

This closes the missing all-Im-tau row convergence cut as an
UNCOMPILED source-level candidate, not a certified proof.
It does NOT yet identify the original exponent-1 integer rows with
the existing complex cotangent row nor finish the entire Epstein
Laurent constant. No Lean/Lake/CI run.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker

/-- Explicit b-dependent constant, finite for every b>0,
including arbitrarily thin elliptic tori. -/
def originalShiftedRowMajorantConstant (b : ℝ) : ℝ :=
  2 * (1 + (1 / b ^ 2) ^ ((5 : ℝ) / 4))

theorem originalShiftedRowMajorantConstant_nonneg (b : ℝ) :
    0 ≤ originalShiftedRowMajorantConstant b := by
  unfold originalShiftedRowMajorantConstant
  positivity

/-- The variable integer frequency M>=1 always contributes
the SAME summable M^(-3/2) power on the entire exponent band. -/
theorem originalIntegerFrequencyPower_bound
    (M p : ℝ) (hM : 1 ≤ M) (hp : (3 : ℝ) / 4 ≤ p) :
    (1 / M ^ 2) ^ p ≤ 1 / M ^ ((3 : ℝ) / 2) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
  have hqpos : 0 < 1 / M ^ 2 := by positivity
  have hqle : (1 / M ^ 2 : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < M ^ 2)).mpr
    nlinarith
  have hpower := Real.rpow_le_rpow_of_exponent_ge
    hqpos hqle hp
  have hexp :
      (1 / M ^ 2) ^ ((3 : ℝ) / 4) =
      1 / M ^ ((3 : ℝ) / 2) := by
    calc
      (1 / M ^ 2) ^ ((3 : ℝ) / 4) =
          (M ^ 2) ^ (-((3 : ℝ) / 4)) := by
            rw [one_div, Real.rpow_neg_eq_inv_rpow]
      _ = (M ^ (2 : ℝ)) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_natCast]
      _ = M ^ (-((3 : ℝ) / 2)) := by
            rw [← Real.rpow_mul hMpos.le]
            congr 1
            ring
      _ = 1 / M ^ ((3 : ℝ) / 2) := by
            rw [Real.rpow_neg hMpos.le]
            rfl
  exact hpower.trans_eq hexp

/-- The fixed imaginary period b costs only a FINITE factor.
Crucially both q<=1 and q>=1 cases are included. -/
theorem originalImaginaryPeriodPower_bound
    (b p : ℝ) (hb : 0 < b)
    (hp0 : (3 : ℝ) / 4 ≤ p)
    (hp1 : p ≤ (5 : ℝ) / 4) :
    (1 / b ^ 2) ^ p ≤
      1 + (1 / b ^ 2) ^ ((5 : ℝ) / 4) := by
  let q : ℝ := 1 / b ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  rcases le_total q 1 with hle | hge
  · have he : q ^ p ≤ q ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hq hle (by linarith)
    simp only [Real.rpow_zero] at he
    have hh : 0 ≤ q ^ ((5 : ℝ) / 4) :=
      Real.rpow_nonneg hq.le _
    dsimp [q] at *
    linarith
  · have he : q ^ p ≤ q ^ ((5 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hge hp1
    dsimp [q] at *
    linarith

/-- The EXACT shift-uniform spectral kernel error, evaluated at
the actual transverse scale (m+1)*b, admits a b-dependent
summable majorant for every a and b>0. -/
theorem originalShiftedRow_scale_majorant
    (b p : ℝ) (hb : 0 < b)
    (hp0 : (3 : ℝ) / 4 ≤ p)
    (hp1 : p ≤ (5 : ℝ) / 4)
    (m : ℕ) :
    2 * (1 / ((((m + 1 : ℕ) : ℝ) * b) ^ 2)) ^ p ≤
      originalShiftedRowMajorantConstant b /
        (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM : 1 ≤ M := by
    dsimp [M]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hbase :
      (1 / (M * b) ^ 2 : ℝ) =
        (1 / M ^ 2) * (1 / b ^ 2) := by
    field_simp [hMpos.ne',hb.ne']
    ring
  have hpower :
      (1 / (M * b) ^ 2) ^ p =
        (1 / M ^ 2) ^ p * (1 / b ^ 2) ^ p := by
    rw [hbase]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hmPower := originalIntegerFrequencyPower_bound M p hM hp0
  have hbPower := originalImaginaryPeriodPower_bound b p hb hp0 hp1
  have hmul :
      (1 / M ^ 2) ^ p * (1 / b ^ 2) ^ p ≤
        (1 / M ^ ((3 : ℝ) / 2)) *
          (1 + (1 / b ^ 2) ^ ((5 : ℝ) / 4)) :=
    mul_le_mul hmPower hbPower
      (Real.rpow_nonneg (by positivity) _)
      (by positivity)
  calc
    2 * (1 / (M * b) ^ 2) ^ p =
        2 * ((1 / M ^ 2) ^ p * (1 / b ^ 2) ^ p) := by
          rw [hpower]
    _ ≤ 2 * ((1 / M ^ ((3 : ℝ) / 2)) *
          (1 + (1 / b ^ 2) ^ ((5 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = originalShiftedRowMajorantConstant b /
          M ^ ((3 : ℝ) / 2) := by
          unfold originalShiftedRowMajorantConstant
          ring

/-- ALL positive imaginary periods b: actual m-th ORIGINAL Z-row
residual is bounded by C_b/(m+1)^1.5. The shifted kernel is
the literal one from the ORIGINAL Fourier eigenvalue quadratic. -/
theorem originalIntegerSpectralRowResidual_majorant_all
    (a b p : ℝ) (hb : 0 < b)
    (hp0 : (3 : ℝ) / 4 ≤ p)
    (hp1 : p ≤ (5 : ℝ) / 4)
    (m : ℕ) :
    |originalIntegerSpectralRowResidual a b p m| ≤
      originalShiftedRowMajorantConstant b /
        (((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  have hr : 0 < originalPositiveFrequencyScale b m := by
    unfold originalPositiveFrequencyScale
    exact mul_pos (by positivity) hb
  have hbase := originalRealIntegerShiftRow_bound_pos
    (originalPositiveFrequencyScale b m) p
    (-(((m + 1 : ℕ) : ℝ) * a))
    hr (by linarith : 1 / 2 < p)
  change |originalIntegerSpectralRowResidual a b p m| ≤ _ at *
  have hmajor := originalShiftedRow_scale_majorant
    b p hb hp0 hp1 m
  calc
    |originalIntegerSpectralRowResidual a b p m| ≤
        2 * (1 / (originalPositiveFrequencyScale b m) ^ 2) ^ p := by
          simpa only [originalIntegerSpectralRowResidual] using hbase
    _ ≤ originalShiftedRowMajorantConstant b /
          (((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
          exact hmajor
    _ = _ := by
          simp only [Nat.cast_add,Nat.cast_one]

/-- Each actual integer Fourier row is continuous in p at 1 for
arbitrarily small b>0. Uses the all-positive-scale DOUBLE-EXPONENT
majorant, not the old false one-exponent comparison at small r. -/
theorem originalIntegerSpectralRowResidual_tendsto_one_all
    (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    Tendsto (fun p : ℝ =>
        originalIntegerSpectralRowResidual a b p m)
      (𝓝 (1 : ℝ))
      (𝓝 (originalIntegerSpectralRowResidual a b 1 m)) := by
  let r := originalPositiveFrequencyScale b m
  let u : ℝ := -(((m + 1 : ℕ) : ℝ) * a)
  let θ := Int.fract u
  have hr : 0 < r := by
    unfold r originalPositiveFrequencyScale
    exact mul_pos (by positivity) hb
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ ≤ 1 := (Int.fract_lt_one _).le
  have hpoint (p : ℝ) (hp : 1 / 2 < p) :
      originalIntegerSpectralRowResidual a b p m =
        actualFractionalShiftedRow r p θ -
          2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r p x) := by
    unfold originalIntegerSpectralRowResidual
    rw [originalRealIntegerShiftRow_eq_fract_pos r p u hr hp]
    rfl
  have htarget := hpoint 1 (by norm_num)
  rw [htarget]
  have hlim := actualFractionalShiftedResidual_tendsto_one_pos
    r θ hr hθ0 hθ1
  apply hlim.congr'
  filter_upwards [Icc_mem_nhds
      (by norm_num : (3 : ℝ) / 4 < 1)
      (by norm_num : (1 : ℝ) < 5 / 4)] with p hp
  exact (hpoint p (by linarith)).symm

/-- The ACTUAL all-b original integer-indexed Epstein row
remainder is continuous at s=1. There are no free uniformity
fields: the shifted-row majorant is explicitly summed. -/
theorem originalIntegerSpectralRemainder_tendsto_one_all
    (a b : ℝ) (hb : 0 < b) :
    Tendsto (originalIntegerSpectralRemainder a b)
      (𝓝 (1 : ℝ))
      (𝓝 (originalIntegerSpectralRemainder a b 1)) := by
  let C : ℝ := originalShiftedRowMajorantConstant b
  have hmajor : Summable (fun m : ℕ =>
      C / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
    convert (actualKronecker_majorant_summable).mul_left C using 1
    ext m
    ring
  have hbound :
      ∀ᶠ p in (𝓝 (1 : ℝ)), ∀ m : ℕ,
      ‖originalIntegerSpectralRowResidual a b p m‖ ≤
        C / (((m : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    filter_upwards [Icc_mem_nhds
        (by norm_num : (3 : ℝ) / 4 < 1)
        (by norm_num : (1 : ℝ) < 5 / 4)] with p hp m
    rw [Real.norm_eq_abs]
    exact originalIntegerSpectralRowResidual_majorant_all
      a b p hb hp.1 hp.2 m
  have hlim :
      Tendsto (fun p : ℝ =>
        ∑' m : ℕ, originalIntegerSpectralRowResidual a b p m)
        (𝓝 (1 : ℝ))
        (𝓝 (∑' m : ℕ,
          originalIntegerSpectralRowResidual a b 1 m)) :=
    tendsto_tsum_of_dominated_convergence hmajor
      (fun m => originalIntegerSpectralRowResidual_tendsto_one_all
        a b hb m) hbound
  simpa only [originalIntegerSpectralRemainder] using
    (tendsto_const_nhds.mul hlim)

end ArithCoh.Jorgenson.ForwardElliptic
