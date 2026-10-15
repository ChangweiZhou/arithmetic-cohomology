import RequestProject.Parshin.AbsoluteBudgetCorestriction.NormParity
import RequestProject.Parshin.AbsoluteBudgetCorestriction.DifferentAccounts
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Aggregation
variable {P I J : Type*} [DecidableEq P]

theorem quadratic_local_mass (baseDegree mass : ℝ) (hdegree : 0 ≤ baseDegree)
    (s : Finset I) (f : I → ℕ) (ordP : I → ℤ) (n : ℤ)
    (hnorm : n=∑ i ∈ s, (f i:ℤ)*ordP i) (hodd : n%2=1)
    (htame : baseDegree*(∑ i ∈ s, (((f i:ℤ)*(ordP i%2):ℤ):ℝ)) ≤ mass) :
    baseDegree ≤ mass := by
  have hh := Parity.odd_norm_weight s f ordP n hnorm hodd
  have hr : (1:ℝ) ≤ ∑ i ∈ s, (((f i:ℤ)*(ordP i%2):ℤ):ℝ) := by exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_left hr hdegree
  nlinarith

/-- Odd norm at each prime of Q(i), with degree sum two, forces different
mass at least two even when the coefficient field is already ramified. -/
theorem quadratic_prime_mass (g : Finset J) (above : J → Finset I)
    (baseDegree mass : J → ℝ) (f : J → I → ℕ) (ordP : J → I → ℤ) (n : J → ℤ)
    (hdegree : ∀ l ∈ g, 0 ≤ baseDegree l) (hdegreeSum : ∑ l ∈ g, baseDegree l=2)
    (hnorm : ∀ l ∈ g, n l=∑ i ∈ above l, (f l i:ℤ)*ordP l i)
    (hodd : ∀ l ∈ g, n l%2=1)
    (htame : ∀ l ∈ g, baseDegree l*(∑ i ∈ above l, (((f l i:ℤ)*(ordP l i%2):ℤ):ℝ)) ≤ mass l) :
    2 ≤ ∑ l ∈ g, mass l := by
  apply Different.quadratic_different_sum g baseDegree mass ?_ hdegreeSum
  intro l hl
  exact quadratic_local_mass _ _ (hdegree l hl) _ _ _ _ (hnorm l hl) (hodd l hl) (htame l hl)

/-- Aggregate complete local accounts into the normalized global lower bound.
The two prime supports can be disjoint without assuming that L is unramified
on the quadratic support. Nonnegative omitted contributions are preserved by
hCoeff and hRelative; the bound is on one discriminant tower. -/
theorem global_mandatory_cost (cusp contact : Finset P) (logp coeffMass quadMass : P → ℝ)
    (dL relative dK : ℝ)
    (hp : ∀ p ∈ cusp ∪ contact, 0 ≤ logp p)
    (hc : ∀ p ∈ cusp, 16 ≤ coeffMass p)
    (hq : ∀ p ∈ contact, 2 ≤ quadMass p)
    (hCoeff : (∑ p ∈ cusp, coeffMass p*logp p/24) ≤ dL)
    (hRelative : (∑ p ∈ contact, quadMass p*logp p/48) ≤ relative)
    (hTower : dL+relative ≤ dK) :
    (2/3)*(∑ p ∈ cusp, logp p)+(1/24)*(∑ p ∈ contact, logp p) ≤ dK := by
  have h₁ : (2/3)*(∑ p ∈ cusp, logp p) ≤ dL := by
    apply le_trans ?_ hCoeff
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p ht => Different.coefficient_prime_cost _ _ (hc p ht) (hp p (Finset.mem_union_left _ ht)))
  have h₂ : (1/24)*(∑ p ∈ contact, logp p) ≤ relative := by
    apply le_trans ?_ hRelative
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p ht
    have hh := Different.reconstruction_prime_cost _ _ (hq p ht) (hp p (Finset.mem_union_right _ ht))
    linarith
  linarith
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Aggregation
