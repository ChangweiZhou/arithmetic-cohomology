module

public import RequestProject.Jorgenson.ForwardOriginalFractionalRowSandwichCore
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Actual all-positive-scale uniform fractional-row residual estimate. Existing checked monotone-integral helper bodies are reused under unique private names. No eta or convergence input is assumed. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

private theorem originalFractionalMonotoneRowTailBounds (f : ℝ → ℝ)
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
        (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).sum_le_integral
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

private theorem originalFractionalMonotoneRowIntegralLeSum (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0)) (hi : IntegrableOn f (Ioi 0))
    (hs : Summable (fun n : ℕ => f n)) :
    (∫ x : ℝ in Ioi 0, f x) ≤ ∑' n : ℕ, f n := by
  have hint := intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop)
  apply le_of_tendsto_of_tendsto' hint hs.hasSum.tendsto_sum_nat
  intro N
  simpa only [zero_add] using
    (ha.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0)).integral_le_sum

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
    simpa only [T, J, Nat.cast_add, Nat.cast_one] using
      (originalFractionalMonotoneRowTailBounds f ha hi hn).2
  have hJU : J ≤ U := originalFractionalMonotoneRowIntegralLeSum f ha hi hs
  have hUT : U = f 0 + T := by
    simpa only [U, T, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
      hs.tsum_eq_zero_add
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
  simpa only [actualFractionalShiftedRow, A, B, J, f,
    actualRealRowKernel, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hbound

end ArithCoh.Jorgenson.ForwardElliptic
end
