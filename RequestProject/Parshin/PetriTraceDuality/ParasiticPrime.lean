import RequestProject.Parshin.PetriTraceDuality.Discriminant
import RequestProject.Parshin.IterationFortyOneB.ThreeAdicDiscriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality

abbrev OldFibre := Quartic (evenCoefficients (-104/51:ℚ) (529/51))

lemma old_trace_determinant :
    Algebra.discr ℚ (basis (evenCoefficients (-104/51:ℚ) (529/51)))=
      (79802062240000:ℚ)/345025251 := by
  rw [even_intrinsic_polynomial_discriminant,IterationForty.quartic_discriminant]
  norm_num [IterationForty.quarticDiscriminant]

/-- Exact valuation of the intrinsic trace determinant in the ramified fibre. -/
theorem old_trace_valuation :
    padicValRat 23 (Algebra.discr ℚ (basis (evenCoefficients (-104/51:ℚ) (529/51))))=2 := by
  letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hn : padicValInt 23 (79802062240000:ℤ)=2 :=
    IterationFortyOneB.valuation_eq_of_exact_divisibility (by norm_num) (by norm_num) (by norm_num)
  have hd : padicValInt 23 (345025251:ℤ)=0 :=
    IterationFortyOneB.valuation_eq_of_exact_divisibility (by norm_num) (by norm_num) (by norm_num)
  rw [old_trace_determinant,padicValRat.div (by norm_num) (by norm_num)]
  have hnq : padicValRat 23 (79802062240000:ℚ)=2 := by
    change padicValRat 23 ((79802062240000:ℤ):ℚ)=2
    rw [padicValRat.of_int,hn]; norm_num
  have hdq : padicValRat 23 (345025251:ℚ)=0 := by
    change padicValRat 23 ((345025251:ℤ):ℚ)=0
    rw [padicValRat.of_int,hd]; norm_num
  rw [hnq,hdq]; norm_num

theorem old_residue_valuation :
    padicValRat 23 (residueGram (evenCoefficients (-104/51:ℚ) (529/51))).det=0 := by
  rw [residueGram_det]; simp

/-- The residue duality equivalence is constructed even at this ramified fibre. -/
def oldResidueEquiv : OldFibre ≃ₗ[ℚ] Module.Dual ℚ OldFibre := residueEquiv _

end ArithCoh.Parshin.PetriTraceDuality
