import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.MWTwist
open scoped BigOperators
def weight (k : ℕ) : ℚ := 1-(Nat.gcd 6 k:ℚ)/6

theorem even_weight_bound (m : ℕ) : weight (2*m)≤2/3 := by
  have hd : 2 ∣ Nat.gcd 6 (2*m) := Nat.dvd_gcd (by decide) ⟨m,rfl⟩
  have hp : 0<Nat.gcd 6 (2*m) := Nat.gcd_pos_of_pos_left _ (by decide)
  have hg : (2:ℚ)≤Nat.gcd 6 (2*m) := by exact_mod_cast Nat.le_of_dvd hp hd
  unfold weight
  linarith

theorem square_factor_budget (m : ℕ) : weight (2*m)≤(2/3)*(m:ℚ) := by
  by_cases hm : m=0
  · subst m
    norm_num [weight]
  · have h := even_weight_bound m
    have hp : (1:ℚ)≤m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
    linarith

/-- Factorization-free upper bound once each nonfixed cusp valuation is 2m. -/
theorem weighted_square_budget {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (ell : ι → ℚ) (hell : ∀ i ∈ s, 0≤ell i) :
    (∑ i ∈ s, weight (2*m i)*ell i)≤(2/3)*∑ i ∈ s, (m i:ℚ)*ell i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_right (square_factor_budget (m i)) (hell i hi)
  simpa [mul_assoc] using h

/-- Exact numerical consequence of the abc radical lower bound. The abc
input itself is a hypothesis, not a newly proved theorem. -/
theorem abc_cusp_lower (S radical logP h eps C C' : ℝ)
    (hS : radical-logP/6≤S) (habc : (2-eps)*h-C≤radical)
    (hP : logP≤4*h+C') : (4/3-eps)*h-C-C'/6≤S := by linarith

/-- These are leading coefficients, not equality of finite arithmetic rows. -/
theorem leading_ratios :
    (9/4:ℚ)*(4/3)=3 ∧ (9/4:ℚ)*(4/3+1/2)=33/8 := by norm_num

theorem leading_score (h beta : ℝ) :
    h-(3*beta/4)*((4/3)*h)=(1-beta)*h := by ring

/-- An upper bound on the actual field cost suffices for the score when
beta is nonnegative; equality of the cost need not be assumed. -/
theorem score_with_errors (J d h beta B C : ℝ)
    (hb : 0≤beta) (hJ : h-B≤J) (hd : d≤(4/3)*h+C) :
    (1-beta)*h-B-(3*beta/4)*C≤J-(3*beta/4)*d := by
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0≤3*beta/4)
  nlinarith

/-- No fixed additive constant can control an unbounded positive slope.
The existence of the geometric ledger satisfying the bound is still required. -/
theorem unbounded_score (h score : ℕ → ℝ) (beta B : ℝ) (hb : beta<1)
    (hgrowth : ∀ M : ℝ, ∃ n, M<h n)
    (hscore : ∀ n, (1-beta)*h n-B≤score n) :
    ∀ C : ℝ, ∃ n, C<score n := by
  intro C
  obtain ⟨n,hn⟩ := hgrowth ((C+B)/(1-beta))
  have hp : 0<1-beta := by linarith
  have he : C+B<(1-beta)*h n := by
    apply (div_lt_iff₀ hp).mp at hn
    simpa [mul_comm] using hn
  exact ⟨n,by linarith [hscore n]⟩

/-- The stated saturation criterion is exact algebra, not a new
Miyaoka-Yau bound or a classification of bielliptic families. -/
theorem saturation_gate (H delta k : ℝ) (hk : 0<k) :
    2*delta+(9/4)*k≤H ↔ (3/4)≤(H-2*delta)/(3*k) := by
  rw [le_div_iff₀ (by positivity : 0<3*k)]
  constructor <;> intro h <;> linarith
/-- Cusp twisting also acts nontrivially on the main component. Its
additional order-two action prevents the apparent tail-only saving. -/
theorem cusp_twist_period_not_smaller : ∀ k : Fin 6,
    6/Nat.gcd 6 k.val≤Nat.lcm (6/Nat.gcd 6 (k.val+3)) 2 := by decide

theorem cusp_twist_cost_not_smaller : ∀ k : Fin 6,
    (1-(Nat.gcd 6 k.val:ℚ)/6)≤
      1-1/(Nat.lcm (6/Nat.gcd 6 (k.val+3)) 2:ℚ) := by
  intro k
  fin_cases k <;> norm_num [Nat.lcm]
/-- Pricing the earlier paired-sixth constructor's planned denominator
field term strengthens its conditional abc obstruction to 125/36. -/
theorem paired_constructor_abc_ratio (s H d : ℝ) (hH : 0<H)
    (hcap : H≤(9/10)*s) (hd : s/2≤d) :
    (125/36)≤(2*s+(9/4)*d)/H := by
  rw [le_div_iff₀ hH]
  nlinarith
end ArithCoh.Parshin.MWTwist

#print axioms ArithCoh.Parshin.MWTwist.even_weight_bound
#print axioms ArithCoh.Parshin.MWTwist.square_factor_budget
#print axioms ArithCoh.Parshin.MWTwist.weighted_square_budget
#print axioms ArithCoh.Parshin.MWTwist.abc_cusp_lower
#print axioms ArithCoh.Parshin.MWTwist.leading_ratios
#print axioms ArithCoh.Parshin.MWTwist.leading_score
#print axioms ArithCoh.Parshin.MWTwist.score_with_errors
#print axioms ArithCoh.Parshin.MWTwist.unbounded_score
#print axioms ArithCoh.Parshin.MWTwist.saturation_gate

#print axioms ArithCoh.Parshin.MWTwist.cusp_twist_period_not_smaller
#print axioms ArithCoh.Parshin.MWTwist.cusp_twist_cost_not_smaller

#print axioms ArithCoh.Parshin.MWTwist.paired_constructor_abc_ratio
