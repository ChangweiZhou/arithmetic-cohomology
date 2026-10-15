import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Hodge
/-- Input from a descended Hodge power on P1 and its metric comparison.
The identity concerns a height realization of that line, not its degree alone
on the positive-genus q-cover, and does not assume a bound on the score. -/
theorem descended_power_comparison (m h H error C : ℝ) (hm : 0<m)
    (hrealization : m*h=(m/3)*H+error) (hmetric : |error| ≤ C) :
    |h-H/3| ≤ C/m := by
  have he : h-H/3=error/m := by apply (eq_div_iff hm.ne').mpr; linarith
  rw [he,abs_div,abs_of_pos hm]
  exact div_le_div_of_nonneg_right hmetric hm.le

/-- A fixed power cancels from the normalized discrepancy. -/
theorem fixed_power_uniform {X : Type*} (m C : ℝ) (hm : 0<m) (h H e : X → ℝ)
    (hrealization : ∀ x, m*h x=(m/3)*H x+e x) (hmetric : ∀ x, |e x| ≤ C) :
    ∃ B : ℝ, ∀ x, |h x-H x/3| ≤ B :=
  ⟨C/m,fun x => descended_power_comparison m (h x) (H x) (e x) C hm (hrealization x) (hmetric x)⟩

/-- Finite bad-place metric bounds remain uniform under normalized averages. -/
theorem weighted_metric_bound {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i=1)
    (he : ∀ i ∈ s, |e i| ≤ C) : |∑ i ∈ s, w i*e i| ≤ C := by
  calc
    |∑ i ∈ s, w i*e i| ≤ ∑ i ∈ s, |w i*e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i*C := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ = C := by rw [← Finset.sum_mul,hsum,one_mul]
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Hodge
