import RequestProject.Parshin.AbsoluteBudgetCorestriction.NormCorestriction
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Parity
variable {ι : Type*}
/-- Signed prime-ideal orders are allowed. The odd mass cannot be inferred
from a rational norm through Q(i), which would duplicate these exponents. -/
theorem weighted_order_split (s : Finset ι) (f : ι → ℕ) (a : ι → ℤ) :
    (∑ i ∈ s, (f i:ℤ)*a i)=
      2*(∑ i ∈ s, (f i:ℤ)*(a i/2))+(∑ i ∈ s, (f i:ℤ)*(a i%2)) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Int.emod_add_ediv (a i) 2
  linear_combination -(f i:ℤ)*hh

theorem weighted_parity_bound (s : Finset ι) (f : ι → ℕ) (a : ι → ℤ) :
    (∑ i ∈ s, (f i:ℤ)*a i)%2 ≤ ∑ i ∈ s, (f i:ℤ)*(a i%2) := by
  have he := weighted_order_split s f a
  have hm : 0 ≤ ∑ i ∈ s, (f i:ℤ)*(a i%2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ (by norm_num)))
  omega

theorem odd_norm_weight (s : Finset ι) (f : ι → ℕ) (a : ι → ℤ) (n : ℤ)
    (hnorm : n=∑ i ∈ s, (f i:ℤ)*a i) (hodd : n%2=1) :
    1 ≤ ∑ i ∈ s, (f i:ℤ)*(a i%2) := by
  rw [hnorm] at hodd
  have h := weighted_parity_bound s f a
  omega

theorem odd_place_exists (s : Finset ι) (f : ι → ℕ) (a : ι → ℤ) (n : ℤ)
    (hnorm : n=∑ i ∈ s, (f i:ℤ)*a i) (hodd : n%2=1) :
    ∃ i ∈ s, a i%2=1 := by
  by_contra hx
  push_neg at hx
  have hz : ∑ i ∈ s, (f i:ℤ)*(a i%2)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h₁ := Int.emod_nonneg (a i) (by norm_num : (2:ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (a i) (by norm_num : (0:ℤ)<2)
    have h₃ := hx i hi
    have hz : a i%2=0 := by omega
    rw [hz,mul_zero]
  have hh := odd_norm_weight s f a n hnorm hodd
  omega

variable {K : Type*} [Field K]
def order (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untop₀

theorem square_order (v : AddValuation K (WithTop ℤ)) (a b t : K)
    (hb : b ≠ 0) (ht : t ≠ 0) (he : a=b*t^2) :
    order v a=order v b+2*order v t := by
  rw [he]
  unfold order
  rw [v.map_mul,v.map_pow]
  rw [WithTop.untop₀_add (v.ne_top_iff.mpr hb) (by simpa using v.ne_top_iff.mpr (pow_ne_zero 2 ht))]
  have hfinite : ((v t).untop₀ : WithTop ℤ)=v t :=
    WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr ht)
  rw [← hfinite]
  norm_cast

theorem class_order_parity (v : AddValuation K (WithTop ℤ)) (a b : K)
    (h : Corestriction.SameSquareClass a b) : order v a%2=order v b%2 := by
  obtain ⟨_,hb,t,ht,he⟩ := h
  have hh := square_order v a b t hb ht he
  omega

theorem parity_at_each_base_prime (v : AddValuation K (WithTop ℤ))
    (a b : K) (h : Corestriction.SameSquareClass a b)
    (s : Finset ι) (f : ι → ℕ) (ordP : ι → ℤ)
    (hnorm : order v a=∑ i ∈ s, (f i:ℤ)*ordP i) (hodd : order v b%2=1) :
    1 ≤ ∑ i ∈ s, (f i:ℤ)*(ordP i%2) := by
  apply odd_norm_weight s f ordP (order v a) hnorm
  rw [class_order_parity v a b h]
  exact hodd
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Parity
