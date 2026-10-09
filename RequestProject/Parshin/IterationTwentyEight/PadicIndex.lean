import RequestProject.Parshin.IterationTwentyEight.PetriCokernel
import RequestProject.Parshin.IterationTwentyEight.SmoothOctic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Actual p-adic integer instantiation of the quotient length producer.
The presented graded module is not claimed to be geometric cohomology. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyEight
open IterationTwentyOne
variable (p : ℕ) [Fact p.Prime]

theorem padic_petri_length (N : ℕ) :
    Module.length ℤ_[p]
      (weightedDegreeTwo ((p:ℤ_[p])^N) ⧸
        LinearMap.range (weightedPetri ((p:ℤ_[p])^N)))=N := by
  have hm : (Ideal.span {(p:ℤ_[p])}).IsMaximal := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  letI : IsSimpleModule ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p:ℤ_[p])}) :=
    isSimpleModule_iff_isCoatom.mpr hm.out
  exact petri_power_length (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)) N

/-- An actual unbounded sequence of cokernel lengths over a fixed ring. -/
theorem padic_petri_unbounded (B : ℕ) : ∃ N : ℕ, 0<N ∧
    (B:ℕ∞) < Module.length ℤ_[p]
      (weightedDegreeTwo ((p:ℤ_[p])^N) ⧸
        LinearMap.range (weightedPetri ((p:ℤ_[p])^N))) := by
  refine ⟨B+1,Nat.succ_pos _,?_⟩
  rw [padic_petri_length]
  exact_mod_cast Nat.lt_succ_self B

end ArithCoh.Parshin.IterationTwentyEight
