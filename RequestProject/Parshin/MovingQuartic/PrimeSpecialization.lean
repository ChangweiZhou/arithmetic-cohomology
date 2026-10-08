import RequestProject.Parshin.K4Pencil.Congruence
import Mathlib.Tactic.FinCases

/-!
# Constant-term dominance for every prime-divisible specialization

A reusable finite polynomial certificate proves exact valuations for all
integer parameters, rather than checking sample parameters. The concrete
polynomial is derived from the supplied coefficient data. Identification
with a ternary-quartic discriminant is a separate, unproved producer.
No stable-discriminant or dyadic reduction assertion is made here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.MovingQuartic
open scoped BigOperators

/-- Each nonconstant monomial has stronger divisibility than the constant
term after substituting any multiple of `p`. Zero coefficients are allowed. -/
theorem finite_sum_dominance {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (e : I → ℕ) (i₀ : I) (he : e i₀ = 0)
    {p : ℕ} [Fact p.Prime] {k : ℤ} (hk : (p : ℤ) ∣ k)
    (hc : a i₀ ≠ 0)
    (hcoeff : ∀ i, i ≠ i₀ →
      (p : ℤ)^(padicValInt p (a i₀)+1) ∣ a i*(p : ℤ)^(e i)) :
    (∑ i, a i*k^(e i)) ≠ 0 ∧
      padicValInt p (∑ i, a i*k^(e i)) = padicValInt p (a i₀) := by
  apply ArithCoh.Parshin.K4Pencil.valuation_stable hc
  have hsum : (∑ i, a i*k^(e i))-a i₀ =
      ∑ i ∈ Finset.univ.erase i₀, a i*k^(e i) := by
    have h := Finset.sum_erase_add Finset.univ (fun i => a i*k^(e i))
      (Finset.mem_univ i₀)
    dsimp only at h
    rw [he, pow_zero, mul_one] at h
    linarith
  rw [hsum]
  apply Finset.dvd_sum
  intro i hi
  rcases hk with ⟨t, rfl⟩
  rw [mul_pow, ← mul_assoc]
  exact (hcoeff i (Finset.mem_erase.mp hi).1).mul_right _

/-- The even polynomial `G₂(k)` from the supplied coefficient JSON, after
`M=k²+2`. This name deliberately records candidate/provenance status. -/
def candidateCoefficients : Fin 16 → ℤ := ![
  1579319996230400, -10413536079801600, 29616097414361600,
  -47294871702140000, 46446471241833100, -29246702939536000,
  12220521999618400, -3414209839193600, 457415398265600,
  74454694348800, -36147291264000, 10283805696000,
  957567590400, -18964480000, 72351744000, 6710886400]

def candidateBoundary (k : ℤ) : ℤ :=
  ∑ i : Fin 16, candidateCoefficients i*k^(2*i.val)

private theorem order_of_divisibility {p v : ℕ} [Fact p.Prime] {c : ℤ}
    (hc : c ≠ 0) (hlo : (p : ℤ)^v ∣ c) (hhi : ¬ (p : ℤ)^(v+1) ∣ c) :
    padicValInt p c = v := by
  rw [padicValInt_dvd_iff] at hlo hhi
  rcases hlo with hz | hlo
  · exact (hc hz).elim
  omega

theorem constant_order {p : ℕ} [Fact p.Prime] :
    padicValInt p (candidateCoefficients 0) =
      if p=2 then 8 else if p=5 then 2 else
        if p=3907 ∨ p=63160673 then 1 else 0 := by
  have hc : candidateCoefficients 0 = 1579319996230400 := rfl
  rw [hc]
  split_ifs with h2 h5 hlarge
  · subst p
    exact order_of_divisibility (by norm_num) (by norm_num) (by norm_num)
  · subst p
    exact order_of_divisibility (by norm_num) (by norm_num) (by norm_num)
  · rcases hlarge with h | h <;> subst p <;>
      exact order_of_divisibility (by norm_num) (by norm_num) (by norm_num)
  · apply padicValInt.eq_zero_of_not_dvd
    have hfactor : (1579319996230400 : ℤ) = 2^8*5^2*3907*63160673 := by norm_num
    rw [hfactor]
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    simp only [hp.dvd_mul]
    intro h
    rcases h with ((h | h) | h) | h
    · exact h2 (Nat.dvd_prime (by norm_num : Nat.Prime 2) |>.mp
        (Int.natCast_dvd_natCast.mp (hp.dvd_of_dvd_pow h)) |>.resolve_left (Fact.out : p.Prime).ne_one)
    · exact h5 (Nat.dvd_prime (by norm_num : Nat.Prime 5) |>.mp
        (Int.natCast_dvd_natCast.mp (hp.dvd_of_dvd_pow h)) |>.resolve_left (Fact.out : p.Prime).ne_one)
    · exact hlarge (Or.inl (Nat.dvd_prime (by norm_num : Nat.Prime 3907) |>.mp
        (Int.natCast_dvd_natCast.mp h) |>.resolve_left (Fact.out : p.Prime).ne_one))
    · exact hlarge (Or.inr (Nat.dvd_prime (by norm_num : Nat.Prime 63160673) |>.mp
        (Int.natCast_dvd_natCast.mp h) |>.resolve_left (Fact.out : p.Prime).ne_one))

theorem coefficient_dominance {p : ℕ} [Fact p.Prime] (i : Fin 16) (hi : i ≠ 0) :
    (p : ℤ)^(padicValInt p (candidateCoefficients 0)+1) ∣
      candidateCoefficients i*(p : ℤ)^(2*i.val) := by
  rw [constant_order]
  by_cases h2 : p=2
  · subst p
    fin_cases i <;> norm_num [candidateCoefficients] at *
  by_cases h5 : p=5
  · subst p
    fin_cases i <;> norm_num [candidateCoefficients] at *
  have hi' : 1 ≤ i.val := by
    by_contra h
    have : i=0 := Fin.ext (by omega)
    contradiction
  split_ifs <;> exact (pow_dvd_pow (p : ℤ) (by omega)).mul_left _

theorem candidate_exact_order {p : ℕ} [Fact p.Prime] {k : ℤ} (hk : (p : ℤ) ∣ k) :
    candidateBoundary k ≠ 0 ∧ padicValInt p (candidateBoundary k) =
      if p=2 then 8 else if p=5 then 2 else
        if p=3907 ∨ p=63160673 then 1 else 0 := by
  have h := finite_sum_dominance candidateCoefficients (fun i => 2*i.val) 0
    (by rfl) hk (by norm_num [candidateCoefficients]) coefficient_dominance
  rw [constant_order] at h
  exact h
end ArithCoh.Parshin.MovingQuartic
