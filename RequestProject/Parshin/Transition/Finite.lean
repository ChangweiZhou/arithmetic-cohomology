module
public import RequestProject.Parshin.Transition.Arithmetic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Transition
open ArithCoh.Parshin.AllPrime

/-- Apply the proved all-prime comparison to each specified divisor pair.
The local discrepancies come from Cartier trait bounds on one fixed normal
model. Support coverage includes two; the degree identity cancels ramification. -/
theorem finite_pair {W : Type*} (primes : Finset ℕ) (places : ℕ → Finset W)
    {e f δ : ℕ → W → ℝ} {c : ℕ → ℝ} {d D : ℝ} {N : ℤ}
    (hd : 0 < d) (hc : ∀ p ∈ primes, 0 ≤ c p)
    (hf : ∀ p ∈ primes, ∀ w ∈ places p, 0 ≤ f p w)
    (hp : ∀ p ∈ primes, p.Prime) (hcover : N.natAbs.primeFactors ⊆ primes)
    (hdegree : ∀ p ∈ primes, ∑ w ∈ places p, e p w*f p w = d)
    (htrait : ∀ p ∈ primes, ∀ w ∈ places p,
      |δ p w-e p w*(padicValInt p N:ℝ)| ≤ c p*e p w)
    (hD : D = ∑ p ∈ primes, ((∑ w ∈ places p, δ p w*f p w)/d)*Real.log p) :
    |D-Real.log (|(N:ℝ)|)| ≤ ∑ p ∈ primes, c p*Real.log p :=
  normalized_comparison primes places hd hc hf hp hcover hdegree htrait hD

theorem boundary_pair_log {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    Real.log |((P u v)^2:ℤ)| = 2*(Real.log |(A u v:ℝ)|+Real.log (B u v:ℝ)) := by
  push_cast
  rw [Real.log_abs,Real.log_pow,← Real.log_abs,log_factorization hu hv]
  norm_num

theorem zero_pair_log : Real.log |((1:ℤ):ℝ)| = 0 := by norm_num

/-- Odd-prime equality isolates the possible discrepancy at two. -/
theorem two_only_cost (primes : Finset ℕ) {c : ℕ → ℝ}
    (hc : ∀ p ∈ primes, p ≠ 2 → c p = 0) :
    (∑ p ∈ primes, c p*Real.log p) = if 2 ∈ primes then c 2*Real.log 2 else 0 := by
  classical
  by_cases h : 2 ∈ primes
  · rw [if_pos h,Finset.sum_eq_single 2]
    · norm_num
    · intro p hp hn; simp only [hc p hp hn,zero_mul]
    · simp [h]
  · rw [if_neg h]; apply Finset.sum_eq_zero
    intro p hp; rw [hc p hp (by intro he; subst p; contradiction),zero_mul]

theorem contact_and_properness {u v : ℤ} {hyp δ0 rH r0 CH C0 : ℝ}
    (hu : u ≠ 0) (hv : 0 < v)
    (hh : hyp = Real.log |(u:ℝ)|+rH)
    (hd : δ0 = 2*(Real.log |(A u v:ℝ)|+Real.log (B u v:ℝ))+r0)
    (hH : |rH| ≤ CH) (h0 : |r0| ≤ C0) :
    hyp ≤ 1/4*δ0+CH+C0/4 ∧
    4*Real.log (max |(u:ℝ)| (v:ℝ))-C0 ≤ δ0 := by
  obtain ⟨ha,huB,hq,hB⟩ := logarithmic_bounds hu hv
  have hheight := log_height_bound hu hv
  have hrH := (abs_le.mp hH).2; have hr0 := (abs_le.mp h0).1
  constructor <;> linarith

theorem local_accounting (ordU ordV ordP : ℝ) :
    28*ordU+18*ordV+2*ordP = 9*(3*ordU+2*ordV)+ordU+2*ordP := by ring
end ArithCoh.Parshin.Transition
