module

public import RequestProject.Jorgenson.ForwardHeatPositiveMellinConvergenceCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! Inverse-power summability from the actual positive heat integral.
Finite partial sums are bounded before any infinite sum/integral exchange;
no ordering, counting asymptotic or Dirichlet summability is supplied. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*} {eigenvalue : ι → ℝ}

theorem SpectralControl.positive_inversePower_summable
    (S : SpectralControl eigenvalue) {p : ℝ} (hp : 1 < p) :
    Summable (fun i : PositiveIndex eigenvalue => 1 / eigenvalue i.val ^ p) := by
  classical
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let W : ℝ → ℝ := fun t =>
    ‖(t : ℂ) ^ ((p : ℂ) - 1) * positiveHeatFunction eigenvalue t‖
  let f : PositiveIndex eigenvalue → ℝ → ℝ :=
    fun i t => t ^ (p - 1) * Real.exp (-t * eigenvalue i.val)
  have hW : Integrable W ν := by
    simpa only [MellinConvergent, smul_eq_mul] using
      (S.positiveHeatFunction_mellinConvergent
        (show 1 < (p : ℂ).re from hp)).norm
  have hWeq (t : ℝ) (ht : 0 < t) :
      W t = t ^ (p - 1) *
        (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) := by
    dsimp only [W]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      S.positiveHeatFunction_eq ht, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  have hfn (i : PositiveIndex eigenvalue) (t : ℝ) (ht : 0 < t) : 0 ≤ f i t :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hfb (i : PositiveIndex eigenvalue) (t : ℝ) (ht : 0 < t) : f i t ≤ W t := by
    rw [hWeq t ht]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    exact (S.positive_heat_summable ht).le_tsum i (fun _ _ => (Real.exp_pos _).le)
  have hfi (i : PositiveIndex eigenvalue) : Integrable (f i) ν := by
    apply hW.mono'
    · have hm : Measurable (f i) := by dsimp only [f]; fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hfn i t ht)]
      exact hfb i t ht
  have hGamma : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (zero_lt_one.trans hp)
  have hint (i : PositiveIndex eigenvalue) :
      ∫ t, f i t ∂ν = (1 / eigenvalue i.val) ^ p * Real.Gamma p := by
    simpa only [f, ν, neg_mul, mul_neg, mul_comm] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (zero_lt_one.trans hp) (S.positive_eigenvalue i)
  have hb (s : Finset (PositiveIndex eigenvalue)) :
      ∑ i ∈ s, (1 / eigenvalue i.val) ^ p * Real.Gamma p ≤ ∫ t, W t ∂ν := by
    calc
      _ = ∑ i ∈ s, ∫ t, f i t ∂ν := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hint i).symm
      _ = ∫ t, ∑ i ∈ s, f i t ∂ν :=
        (integral_finset_sum s (fun i _ => hfi i)).symm
      _ ≤ ∫ t, W t ∂ν := by
        apply integral_mono_ae (integrable_finset_sum s (fun i _ => hfi i)) hW
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [hWeq t ht]
        simp only [f, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((S.positive_heat_summable ht).sum_le_tsum s (fun _ _ => (Real.exp_pos _).le))
          (Real.rpow_nonneg ht.le _)
  have hsum : Summable (fun i : PositiveIndex eigenvalue =>
      (1 / eigenvalue i.val) ^ p * Real.Gamma p) :=
    summable_of_sum_le
      (fun i => mul_nonneg (Real.rpow_nonneg (one_div_nonneg.mpr (S.positive_eigenvalue i).le) _) hGamma.le) hb
  have hdiv := hsum.div_const (Real.Gamma p)
  have heq (i : PositiveIndex eigenvalue) :
      ((1 / eigenvalue i.val) ^ p * Real.Gamma p) / Real.Gamma p =
        1 / eigenvalue i.val ^ p := by
    rw [mul_div_cancel_right₀ _ hGamma.ne']
    simp only [one_div, Real.inv_rpow (S.positive_eigenvalue i).le]
  simpa only [heq] using hdiv

end ArithCoh.Jorgenson.ForwardHeatZeta
