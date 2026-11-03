import RequestProject.Parshin.Petri_branch.Evaluation
import Mathlib.NumberTheory.Padics.PadicIntegers

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma five_unit_576 : IsUnit (-576:ℤ_[5]) := by
  apply PadicInt.isUnit_iff.mpr
  have hn : ‖(576:ℤ_[5])‖=1 := (PadicInt.norm_natCast_eq_one_iff).mpr (by decide)
  simpa only [norm_neg] using hn

/-- The explicit canonical three-row matrix also has unit content at 5. -/
theorem prime_five_canonical_primitive :
    rowMinorIdeal ( !![1,0,0;1,1,1;1,-1,1] : Matrix (Fin 3) (Fin 3) ℤ_[5])=⊤ := by
  apply row_minor_ideal_top _ id
  have hd : rowMinor ( !![1,0,0;1,1,1;1,-1,1] : Matrix (Fin 3) (Fin 3) ℤ_[5]) id=2 := by
    simpa [rowMinor] using (canonical_three_det (R:=ℤ_[5]))
  rw [hd]
  apply PadicInt.isUnit_iff.mpr
  exact (PadicInt.norm_natCast_eq_one_iff).mpr (by decide)

/-- The integral primitive evaluation packet has unit content, produced
from the computed determinant, not an assumed target valuation. -/
theorem prime_five_packet_primitive (w : Fin 5→ℤ_[5]) (hw : w 0=1) :
    rowMinorIdeal (evaluationSix ![0,1,2,3,4] w)=⊤ := by
  apply row_minor_ideal_top _ id
  have hd : rowMinor (evaluationSix ![0,1,2,3,4] w) id=-576 := by
    simpa [rowMinor,hw] using integer_packet_det w
  rw [hd]
  exact five_unit_576

/-- Full Plucker content of the actual Petri composite, for arbitrary s. -/
theorem prime_five_composite_content (w : Fin 5→ℤ_[5]) (hw : w 0=1) (s : ℤ_[5]) :
    rowMinorIdeal (evaluationSix ![0,1,2,3,4] w*PrymDoubleConic.petriMatrix s)=Ideal.span {s} := by
  rw [row_minor_ideal_mul,prime_five_packet_primitive w hw,
    PrymDoubleConic.petriMatrix_det,Ideal.mul_top]

/-- Exact p-adic norm comparison records the Petri index without supplying it
as a desired valuation. Actual geometric point lifts remain separate. -/
theorem prime_five_composite_norm (w : Fin 5→ℤ_[5]) (hw : w 0=1) (s : ℤ_[5]) :
    ‖(evaluationSix ![0,1,2,3,4] w*PrymDoubleConic.petriMatrix s).det‖=‖s‖ := by
  rw [integer_packet_composite_det,hw,mul_one,norm_mul]
  have hn := PadicInt.isUnit_iff.mp five_unit_576
  rw [hn,one_mul]

end ArithCoh.Parshin.Petri_branch
