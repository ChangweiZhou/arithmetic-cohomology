import RequestProject.Parshin.IterationFifteen.PencilAlgebra

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen

def exceptionalPrimes : Fin 10 → ℕ := ![2,3,5,11,13,19,61,109,137,149]
def exceptionalResidues : Fin 10 → ℕ := ![1,2,1,2,2,1,1,1,1,1]
def arithmeticParameter (k : ℕ) : ℕ := 7065897486221+11063029275870*k

theorem exceptional_primes_prime (i : Fin 10) : (exceptionalPrimes i).Prime := by
  fin_cases i <;> decide

theorem progression_residues (k : ℕ) (i : Fin 10) :
    arithmeticParameter k % exceptionalPrimes i=exceptionalResidues i := by
  unfold arithmeticParameter
  rw [Nat.add_mod,Nat.mul_mod]
  fin_cases i <;> norm_num [exceptionalPrimes,exceptionalResidues]

theorem progression_strict (k : ℕ) : arithmeticParameter k<arithmeticParameter (k+1) := by
  unfold arithmeticParameter
  omega

theorem progression_injective : Function.Injective arithmeticParameter := by
  intro a b h
  unfold arithmeticParameter at h
  omega

theorem progression_large (k : ℕ) : 10000≤arithmeticParameter k := by
  unfold arithmeticParameter
  omega

theorem residue_discriminants_nonzero (i : Fin 9) :
    discriminantCandidate ((exceptionalResidues i.succ:ℕ):ZMod (exceptionalPrimes i.succ))≠0 := by
  fin_cases i <;> decide

/-- The raw candidate is a unit at the selected odd residue classes.
The conclusion is a ZMod assertion, not yet smoothness of a stable model. -/
theorem progression_odd_candidates_nonzero (k : ℕ) (i : Fin 9) :
    discriminantCandidate ((arithmeticParameter k:ℕ):ZMod (exceptionalPrimes i.succ))≠0 := by
  have ht : ((arithmeticParameter k:ℕ):ZMod (exceptionalPrimes i.succ))=
      ((exceptionalResidues i.succ:ℕ):ZMod (exceptionalPrimes i.succ)) := by
    rw [← ZMod.natCast_mod (arithmeticParameter k) (exceptionalPrimes i.succ),
      progression_residues]
  rw [ht]
  exact residue_discriminants_nonzero i

end ArithCoh.Parshin.IterationFifteen
