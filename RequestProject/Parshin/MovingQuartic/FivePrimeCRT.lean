import RequestProject.Parshin.MovingQuartic.PrimitiveBoundary
import RequestProject.Parshin.MovingQuartic.SimpleRootLift
import Mathlib.Data.Nat.ChineseRemainder

/-! Simultaneous arbitrarily deep divisibility of the actual candidate
polynomial. Finite simple roots are checked in the kernel; Hensel lifting
and CRT produce parameters at every depth. Stable node thickness is not
identified with these polynomial valuations here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
open scoped BigOperators Function

def selectedPrime : Fin 5 → ℕ := ![3,5,7,17,31]
def selectedRoot : Fin 5 → ℤ := ![1,2,2,1,3]
def selectedInverse : Fin 5 → ℤ := ![2,3,5,2,4]

theorem selected_simple_root (i : Fin 5) :
    (selectedPrime i : ℤ) ∣ primitivePolynomial.eval (selectedRoot i) ∧
    (selectedPrime i : ℤ) ∣
      selectedInverse i*primitivePolynomial.derivative.eval (selectedRoot i)-1 := by
  fin_cases i <;>
    norm_num [selectedPrime, selectedRoot, selectedInverse,
      primitivePolynomial, primitiveCoefficients, candidateCoefficients,
      derivative_sum, derivative_mul, derivative_pow, eval_finset_sum, Fin.sum_univ_succ]

theorem selected_roots_all_orders (n : ℕ) (hn : 1 ≤ n) (i : Fin 5) :
    ∃ r : ℤ, (selectedPrime i : ℤ) ∣ r-selectedRoot i ∧
      (selectedPrime i : ℤ)^n ∣ primitivePolynomial.eval r :=
  simple_roots_all_orders primitivePolynomial
    (selected_simple_root i).1 (selected_simple_root i).2 n hn

theorem root_natural_representative (P : Polynomial ℤ) {m : ℕ}
    (hm : 0 < m) {r : ℤ} (hr : (m : ℤ) ∣ P.eval r) :
    ∃ b : ℕ, b < m ∧ (m : ℤ) ∣ (b : ℤ)-r ∧ (m : ℤ) ∣ P.eval b := by
  let b := (r%(m : ℤ)).toNat
  have hlo : 0 ≤ r%(m : ℤ) := Int.emod_nonneg _ (by omega)
  have he : (b : ℤ) = r%(m : ℤ) := Int.toNat_of_nonneg hlo
  have hd : (m : ℤ) ∣ (b : ℤ)-r := by
    rw [he]
    use -(r/(m : ℤ))
    have hh := Int.emod_add_mul_ediv r (m : ℤ)
    nlinarith
  refine ⟨b, ?_, hd, ?_⟩
  · have hhi := Int.emod_lt_of_pos r (show (0 : ℤ) < (m : ℤ) by exact_mod_cast hm)
    dsimp [b]
    omega
  · have h := dvd_add (polynomial_congruent P hd) hr
    convert h using 1 <;> ring

def crtModulus (n : ℕ) : Fin 6 → ℕ :=
  Fin.cases 2 (fun i => selectedPrime i ^ n)

theorem crt_moduli_positive (n : ℕ) (i : Fin 6) : 0 < crtModulus n i := by
  cases i using Fin.cases with
  | zero => norm_num [crtModulus]
  | succ i =>
    change 0 < selectedPrime i^n
    apply pow_pos
    fin_cases i <;> norm_num [selectedPrime]

theorem crt_moduli_coprime (n : ℕ) :
    Set.Pairwise (Finset.univ : Finset (Fin 6)) (Nat.Coprime on crtModulus n) := by
  intro i _ j _ hij
  have htwo : ∀ j : Fin 5, Nat.Coprime 2 (selectedPrime j) := by
    intro j
    fin_cases j <;> norm_num [selectedPrime]
  have hpair : ∀ i j : Fin 5, i≠j → Nat.Coprime (selectedPrime i) (selectedPrime j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [selectedPrime, Fin.ext_iff] at *
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact (htwo j).pow_right n
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (htwo i).symm.pow_left n
    | succ j => exact (hpair i j (fun h => hij (congrArg Fin.succ h))).pow n n

theorem crt_moduli_product (n : ℕ) :
    (∏ i : Fin 6, crtModulus n i) = 2*55335^n := by
  simp [crtModulus, selectedPrime, Fin.prod_univ_succ]
  rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  norm_num

/-- Every depth has a positive odd representative with simultaneous
divisibility at all five primes and a proven height bound. -/
theorem five_prime_parameters (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ k < 2*55335^n ∧ Odd k ∧
      ∀ i : Fin 5, (selectedPrime i : ℤ) ∣ (k : ℤ)-selectedRoot i ∧
        (selectedPrime i : ℤ)^n ∣ primitivePolynomial.eval k := by
  have hroots : ∀ i : Fin 5, ∃ b : ℕ,
      b < selectedPrime i^n ∧ (selectedPrime i : ℤ) ∣ (b : ℤ)-selectedRoot i ∧
        (selectedPrime i : ℤ)^n ∣ primitivePolynomial.eval b := by
    intro i
    obtain ⟨r, hrbase, hr⟩ := selected_roots_all_orders n hn i
    have hp : 0 < selectedPrime i := by fin_cases i <;> norm_num [selectedPrime]
    obtain ⟨b, hb, hbr, hroot⟩ :=
      root_natural_representative primitivePolynomial (pow_pos hp n)
        (by simpa only [Int.natCast_pow] using hr)
    have hd : (selectedPrime i : ℤ)^n ∣ (b : ℤ)-r := by
      simpa only [Int.natCast_pow] using hbr
    have h := dvd_add ((dvd_pow_self (selectedPrime i : ℤ) (by omega : n≠0)).trans hd) hrbase
    refine ⟨b, hb, ?_, ?_⟩
    · convert h using 1 <;> ring
    · simpa only [Int.natCast_pow] using hroot
  choose b hb hbase hroot using hroots
  let a : Fin 6 → ℕ := Fin.cases 1 b
  have hmod : ∀ i ∈ (Finset.univ : Finset (Fin 6)), crtModulus n i ≠ 0 :=
    fun i _ => (crt_moduli_positive n i).ne'
  let k := Nat.chineseRemainderOfFinset a (crtModulus n) Finset.univ hmod
    (crt_moduli_coprime n)
  have htwo : Nat.ModEq 2 k.val 1 := by
    simpa [a, crtModulus] using k.property 0 (Finset.mem_univ 0)
  have hodd : Odd k.val := by
    rw [Nat.odd_iff]
    exact htwo
  refine ⟨k.val, ?_, ?_, hodd, ?_⟩
  · obtain ⟨t, ht⟩ := hodd
    omega
  · have h := Nat.chineseRemainderOfFinset_lt_prod a (crtModulus n) hmod
      (crt_moduli_coprime n)
    rwa [crt_moduli_product] at h
  · intro i
    have hki : Nat.ModEq (selectedPrime i^n) k.val (b i) := by
      simpa [a, crtModulus] using k.property i.succ (Finset.mem_univ i.succ)
    have hd : (selectedPrime i : ℤ)^n ∣ (k.val : ℤ)-(b i : ℤ) := by
      simpa only [Int.natCast_pow] using hki.symm.dvd
    constructor
    · have h := dvd_add ((dvd_pow_self (selectedPrime i : ℤ) (by omega : n≠0)).trans hd)
        (hbase i)
      convert h using 1 <;> ring
    · have h := dvd_add (polynomial_congruent primitivePolynomial hd) (hroot i)
      convert h using 1 <;> ring

theorem selected_boundary_order {n : ℕ} {k : ℤ} (i : Fin 5)
    (hq : (selectedPrime i : ℤ)^n ∣ primitivePolynomial.eval k) :
    n+(if selectedPrime i=5 then 2 else 0) ≤
      padicValInt (selectedPrime i) (candidateBoundary k) := by
  have hp : Nat.Prime (selectedPrime i) := by
    fin_cases i <;> norm_num [selectedPrime]
  letI : Fact (Nat.Prime (selectedPrime i)) := ⟨hp⟩
  have hc : (selectedPrime i : ℤ)^(if selectedPrime i=5 then 2 else 0) ∣ 100 := by
    fin_cases i <;> norm_num [selectedPrime]
  have hd : (selectedPrime i : ℤ)^(n+(if selectedPrime i=5 then 2 else 0)) ∣
      candidateBoundary k := by
    rw [candidate_content, Nat.add_comm, pow_add]
    exact mul_dvd_mul hc hq
  rw [padicValInt_dvd_iff] at hd
  exact hd.resolve_left (candidate_ne_zero k)

/-- Uniform valuation output, with no stable-discriminant identification. -/
theorem five_prime_parameters_with_orders (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ k < 2*55335^n ∧
      candidateBoundary k ≠ 0 ∧ padicValInt 2 (candidateBoundary k)=2 ∧
      ∀ i : Fin 5, (selectedPrime i : ℤ) ∣ (k : ℤ)-selectedRoot i ∧
        n+(if selectedPrime i=5 then 2 else 0) ≤
          padicValInt (selectedPrime i) (candidateBoundary k) := by
  obtain ⟨k, hk, hb, ho, hp⟩ := five_prime_parameters n hn
  have ho' : Odd (k : ℤ) := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨(t : ℤ), by exact_mod_cast ht⟩
  have hv := odd_candidate_order ho'
  exact ⟨k, hk, hb, hv.1, hv.2, fun i =>
    ⟨(hp i).1, selected_boundary_order i (hp i).2⟩⟩

end ArithCoh.Parshin.MovingQuartic
