import RequestProject.Parshin.IterationForty.IntegralDiscriminant
import RequestProject.Parshin.ArithmeticWeierstrassContact.Cokernel
import RequestProject.Parshin.IterationTwentyEight.PetriCokernel
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicCompensation
open scoped BigOperators
/-- Actual positive integer whose factors give the candidate odd-node ledger. -/
def movingInteger (m : ℕ) : ℕ := 4*5^(4*m)-1
lemma moving_large (m : ℕ) : 5^(4*m)<movingInteger m := by
  have hp : 1≤5^(4*m) := Nat.one_le_pow _ _ (by decide)
  unfold movingInteger
  omega
lemma moving_ne_zero (m : ℕ) : movingInteger m≠0 := by
  exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (moving_large m))
lemma moving_mod_two (m : ℕ) : movingInteger m % 2=1 := by
  have hp : 1≤5^(4*m) := Nat.one_le_pow _ _ (by decide)
  have he : movingInteger m+1=4*5^(4*m) := by unfold movingInteger; omega
  have hh := congrArg (fun n : ℕ => n%2) he
  dsimp only at hh
  rw [Nat.add_mod,Nat.mul_mod] at hh
  norm_num at hh
  omega
lemma moving_mod_five (m : ℕ) (hm : 0<m) : movingInteger m % 5=4 := by
  have hp : 1≤5^(4*m) := Nat.one_le_pow _ _ (by decide)
  have he : movingInteger m+1=4*5^(4*m) := by unfold movingInteger; omega
  have h5 : (5^(4*m):ℕ)%5=0 := by
    rw [Nat.pow_mod]
    simp [zero_pow (by omega : 4*m≠0)]
  have hh := congrArg (fun n : ℕ => n%5) he
  dsimp only at hh
  rw [Nat.add_mod,Nat.mul_mod,h5] at hh
  norm_num at hh
  omega
lemma ledger_prime_support (m : ℕ) (hm : 0<m) {q : ℕ}
    (hq : q∈(movingInteger m).factorization.support) :
    q.Prime ∧ q≠2 ∧ q≠5 := by
  have hp : q.Prime ∧ q∣movingInteger m ∧ movingInteger m≠0 := by simpa using hq
  refine ⟨hp.1,?_,?_⟩
  · intro h; subst q
    have hh := Nat.mod_eq_zero_of_dvd hp.2.1
    rw [moving_mod_two] at hh
    contradiction
  · intro h; subst q
    have hh := Nat.mod_eq_zero_of_dvd hp.2.1
    rw [moving_mod_five m hm] at hh
    contradiction
/-- Prime-factor ledger constructed from the actual integer, not supplied as
an input asserting the desired compensation. Stable-boundary transport is separate. -/
def finiteLedger (m : ℕ) : ℝ :=
  ∑ q ∈ (movingInteger m).factorization.support,
    2*((movingInteger m).factorization q:ℝ)*Real.log (q:ℝ)
lemma finiteLedger_exact (m : ℕ) : finiteLedger m=2*Real.log (movingInteger m:ℝ) := by
  rw [IterationForty.log_nat_factorization (moving_ne_zero m),Finset.mul_sum]
  unfold finiteLedger
  apply Finset.sum_congr rfl
  intro q hq
  ring
lemma finiteLedger_lower (m : ℕ) : 8*(m:ℝ)*Real.log 5<finiteLedger m := by
  have hh := Real.log_lt_log (by positivity : (0:ℝ)<(5^(4*m):ℕ))
    (show ((5^(4*m):ℕ):ℝ)<(movingInteger m:ℝ) by exact_mod_cast moving_large m)
  rw [Nat.cast_pow,Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [finiteLedger_exact]
  push_cast at hh
  linarith
lemma finite_compensation (m : ℕ) :
    (m:ℝ)*Real.log 5-2*finiteLedger m < -15*(m:ℝ)*Real.log 5 := by
  have hh := finiteLedger_lower m
  linarith
/-- Instantiate the existing actual weighted-Petri quotient over Z5. -/
lemma weightedPetri_length (m : ℕ) :
    Module.length ArithmeticWeierstrassContact.Z5
      (IterationTwentyOne.weightedDegreeTwo ((5:ArithmeticWeierstrassContact.Z5)^m) ⧸
        LinearMap.range (IterationTwentyOne.weightedPetri ((5:ArithmeticWeierstrassContact.Z5)^m)))=m := by
  rw [IterationTwentyEight.petri_cokernel_length,
    ArithmeticWeierstrassContact.five_power_order]
end ArithCoh.Parshin.DoubleConicCompensation
