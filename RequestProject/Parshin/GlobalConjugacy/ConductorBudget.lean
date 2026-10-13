import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Exact arithmetic consequences of local conductor laws and the already
computed biquadratic discriminant inventory. Character theory and the
conductor-discriminant formula are explicit hypotheses, not new axioms. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.GlobalConjugacy.ConductorBudget

def ConductorProductLaw (a b c : ℝ) : Prop :=
  (a < b → c=b) ∧ (b < a → c=a) ∧ (a=b → 0 ≤ c ∧ c ≤ a)

theorem conductor_change (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ConductorProductLaw a b c) : |c-a| ≤ b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [h.1 hab, abs_of_nonneg (by linarith : 0 ≤ b-a)]
    linarith
  · obtain ⟨hc,hca⟩ := h.2.2 hab
    rw [abs_of_nonpos (by linarith : c-a ≤ 0)]
    linarith
  · rw [h.2.1 hab, sub_self, abs_zero]
    exact hb

theorem weighted_change {ι : Type*} (s : Finset ι) (a b c wt : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hw : ∀ j ∈ s, 0 ≤ wt j)
    (h : ∀ j ∈ s, ConductorProductLaw (a j) (b j) (c j)) :
    |∑ j ∈ s, wt j*(c j-a j)| ≤ ∑ j ∈ s, wt j*b j := by
  calc
    _ ≤ ∑ j ∈ s, |wt j*(c j-a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
      rw [abs_mul, abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left (conductor_change _ _ _ (ha j hj) (hb j hj) (h j hj)) (hw j hj)

/-- `c0=a0` records the published equality of OLD product and sigma norms.
`a2=a0` is the global conjugacy input. No new maximal-order computation. -/
theorem tower_change (base ordered a0 c0 a2 c2 : ℝ)
    (hold : c0=a0) (hconj : a2=a0) (hproduct : |c2-a2| ≤ ordered) :
    |(base+ordered+a2+c2)/96-(base+ordered+a0+c0)/96| ≤ ordered/96 := by
  have he : (base+ordered+a2+c2)/96-(base+ordered+a0+c0)/96=(c2-a2)/96 := by
    rw [hold, hconj]
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ)<96)]
  exact div_le_div_of_nonneg_right hproduct (by norm_num)

theorem dyadic_coefficient : Real.log 16/96=Real.log 2/24 := by
  have h : Real.log (2^4 : ℝ)=4*Real.log 2 := by rw [Real.log_pow]; norm_num
  norm_num at h
  linarith

theorem specified_tower_bound (base a0 c0 a2 c2 : ℝ)
    (hold : c0=a0) (hconj : a2=a0) (hp : |c2-a2| ≤ Real.log 16) :
    |(base+Real.log 16+a2+c2)/96-(base+Real.log 16+a0+c0)/96| ≤ Real.log 2/24 := by
  rw [← dyadic_coefficient]
  exact tower_change _ _ _ _ _ _ hold hconj hp

theorem score_change (d0 d2 : ℝ) (h : |d2-d0| ≤ Real.log 2/24) :
    |(-3*d2)-(-3*d0)| ≤ Real.log 2/8 := by
  have he : (-3*d2)-(-3*d0)=(-3)*(d2-d0) := by ring
  rw [he, abs_mul]
  norm_num
  linarith

theorem odd_change_zero (a c : ℝ) (h : ConductorProductLaw a 0 c) (ha : 0 ≤ a) : c=a := by
  have hz := conductor_change a 0 c ha (by rfl) h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end ArithCoh.Parshin.GlobalConjugacy.ConductorBudget
