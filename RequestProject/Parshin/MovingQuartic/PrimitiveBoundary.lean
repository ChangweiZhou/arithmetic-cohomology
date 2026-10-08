import RequestProject.Parshin.MovingQuartic.PrimeSpecialization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-! Arithmetic of the supplied candidate boundary polynomial, uniformly in
the integer parameter. None of these statements identifies a geometric
discriminant or a stable reduction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
open scoped BigOperators

def primitiveCoefficients (i : Fin 16) : ℤ := candidateCoefficients i / 100

def primitivePolynomial : Polynomial ℤ :=
  ∑ i : Fin 16, C (primitiveCoefficients i) * X^(2*i.val)

theorem coefficients_content (i : Fin 16) :
    100 * primitiveCoefficients i = candidateCoefficients i := by
  fin_cases i <;> norm_num [primitiveCoefficients, candidateCoefficients]

theorem primitive_eval (k : ℤ) :
    primitivePolynomial.eval k = ∑ i : Fin 16, primitiveCoefficients i*k^(2*i.val) := by
  simp [primitivePolynomial, eval_finset_sum]

theorem candidate_content (k : ℤ) :
    candidateBoundary k = 100 * primitivePolynomial.eval k := by
  rw [primitive_eval, Finset.mul_sum]
  unfold candidateBoundary
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, coefficients_content]

theorem candidate_congruent {m a b : ℤ} (hab : m ∣ a-b) :
    m ∣ candidateBoundary a-candidateBoundary b := by
  rw [candidate_content, candidate_content, ← mul_sub]
  exact (hab.trans (Polynomial.sub_dvd_eval_sub a b primitivePolynomial)).mul_left 100

theorem dyadic_coefficients (i : Fin 16) :
    (8 : ℤ) ∣ candidateCoefficients i - (if i=4 then 4 else 0) := by
  fin_cases i <;> norm_num [candidateCoefficients, Fin.ext_iff]

theorem candidate_mod_eight (k : ℤ) :
    (8 : ℤ) ∣ candidateBoundary k - 4*k^8 := by
  have hs : (8 : ℤ) ∣ ∑ i : Fin 16,
      (candidateCoefficients i-(if i=4 then 4 else 0))*k^(2*i.val) :=
    Finset.dvd_sum (fun i _ => (dyadic_coefficients i).mul_right _)
  have he : (∑ i : Fin 16,
      (candidateCoefficients i-(if i=4 then 4 else 0))*k^(2*i.val)) =
      candidateBoundary k - 4*k^8 := by
    simp only [sub_mul, Finset.sum_sub_distrib, candidateBoundary]
    simp
  rwa [he] at hs

theorem odd_candidate_order {k : ℤ} (hk : Odd k) :
    candidateBoundary k ≠ 0 ∧ padicValInt 2 (candidateBoundary k) = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rcases (hk.pow : Odd (k^8)) with ⟨t, ht⟩
  have hpow : (8 : ℤ) ∣ 4*k^8-4 := by
    use t
    rw [ht]
    ring
  have hdiff : (8 : ℤ) ∣ candidateBoundary k-4 := by
    have h := dvd_add (candidate_mod_eight k) hpow
    convert h using 1 <;> ring
  have hval : padicValInt 2 (4 : ℤ) = 2 := by
    change padicValNat 2 (2^2) = 2
    exact padicValNat.prime_pow 2
  have h := ArithCoh.Parshin.K4Pencil.valuation_stable (p := 2)
    (c := 4) (v := candidateBoundary k) (by norm_num)
    (by simpa [hval] using hdiff)
  simpa [hval] using h

theorem primitive_residues_eleven (r : Fin 11) :
    ¬ (11 : ℤ) ∣ primitivePolynomial.eval r.val := by
  fin_cases r <;>
    norm_num [primitivePolynomial, primitiveCoefficients, candidateCoefficients,
      Fin.sum_univ_succ, eval_finset_sum]

theorem primitive_no_root_mod_eleven (k : ℤ) :
    ¬ (11 : ℤ) ∣ primitivePolynomial.eval k := by
  have hlo : 0 ≤ k % 11 := Int.emod_nonneg _ (by norm_num)
  have hhi : k % 11 < 11 := Int.emod_lt_of_pos _ (by norm_num)
  let r : Fin 11 := ⟨(k%11).toNat, by omega⟩
  have he : (r.val : ℤ) = k%11 := by dsimp [r]; omega
  have hd : (11 : ℤ) ∣ k-r.val := by
    rw [he]
    use k/11
    omega
  have h := hd.trans (Polynomial.sub_dvd_eval_sub k r.val primitivePolynomial)
  intro hk
  apply primitive_residues_eleven r
  have hh := dvd_sub hk h
  convert hh using 1 <;> ring

theorem primitive_ne_zero (k : ℤ) : primitivePolynomial.eval k ≠ 0 := by
  intro h
  exact primitive_no_root_mod_eleven k (by rw [h]; exact dvd_zero _)

theorem candidate_ne_zero (k : ℤ) : candidateBoundary k ≠ 0 := by
  rw [candidate_content]
  exact mul_ne_zero (by norm_num) (primitive_ne_zero k)

end ArithCoh.Parshin.MovingQuartic
