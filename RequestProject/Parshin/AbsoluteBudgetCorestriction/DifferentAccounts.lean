import RequestProject.Parshin.AbsoluteBudgetCorestriction.NewtonCubic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Different
variable {ι κ : Type*}
/-- Sum the local lower bounds across ALL completions. The degree equation
and the different exponents are actual local arithmetic inputs. -/
theorem cubic_different_sum (s : Finset ι) (e f d : ι → ℝ)
    (he : ∀ i ∈ s, 3 ≤ e i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hd : ∀ i ∈ s, e i-1 ≤ d i)
    (hdegree : ∑ i ∈ s, f i*e i=24) :
    16 ≤ ∑ i ∈ s, f i*d i := by
  have hh : (2/3)*(∑ i ∈ s, f i*e i) ≤ ∑ i ∈ s, f i*d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (Newton.normalized_different (e i) (d i) (he i hi) (hd i hi)) (hf i hi)
    nlinarith
  rw [hdegree] at hh
  norm_num at hh
  exact hh

theorem coefficient_prime_cost (mass logp : ℝ) (hmass : 16 ≤ mass) (hp : 0 ≤ logp) :
    (2/3)*logp ≤ mass*logp/24 := by nlinarith

/-- Residue degrees of the primes of Q(i) above an odd rational prime sum
to two. Local quadratic different mass is at least that degree at each prime.
No unramifiedness assumption on L is used. -/
theorem quadratic_different_sum (s : Finset κ) (f0 localMass : κ → ℝ)
    (hmass : ∀ l ∈ s, f0 l ≤ localMass l) (hbase : ∑ l ∈ s, f0 l=2) :
    2 ≤ ∑ l ∈ s, localMass l := by
  rw [← hbase]
  exact Finset.sum_le_sum hmass

theorem reconstruction_prime_cost (mass logp : ℝ) (hmass : 2 ≤ mass) (hp : 0 ≤ logp) :
    logp/24 ≤ mass*logp/48 := by nlinarith

/-- Combine the two stages of ONE field tower. The local different laws and
logarithmic discriminant tower equality are hypotheses, not a BMY premise. -/
theorem field_cost_lower (dL dM dK rel C3 O2 : ℝ)
    (hcubic : (2/3)*C3 ≤ dL) (hquadratic : O2/24 ≤ rel)
    (htower : dM=dL+rel) (hcontaining : dM ≤ dK) :
    (2/3)*C3+O2/24 ≤ dK := by linarith

theorem extend_field_monotone (dSmall dLarge rel : ℝ)
    (htower : dLarge=dSmall+rel) (hrel : 0 ≤ rel) : dSmall ≤ dLarge := by linarith

/-- Omitting uncertified prime factors weakens a nonnegative lower bound. -/
theorem partial_support_lower (s t : Finset ι) (w : ι → ℝ)
    (hst : s ⊆ t) (hw : ∀ i ∈ t, 0 ≤ w i) : ∑ i ∈ s, w i ≤ ∑ i ∈ t, w i :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun i hi _ => hw i hi)

theorem single_field_cost_not_two (d lower₁ lower₂ : ℝ)
    (h : lower₁+lower₂ ≤ d) : 3*d ≥ 3*lower₁+3*lower₂ := by linarith
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Different
