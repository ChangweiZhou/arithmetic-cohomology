import RequestProject.Parshin.PetriTraceDuality.PluckerPacket
import Mathlib.RingTheory.Localization.Away.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R] [Algebra ℤ R]
  [IsLocalization.Away (10:ℤ) R]

theorem five_unit : IsUnit (5:R) := by
  have h := IsLocalization.Away.isUnit_of_dvd (S:=R) (10:ℤ) (r:=5) (by norm_num)
  simpa using h

theorem two_unit : IsUnit (2:R) := by
  have h := IsLocalization.Away.isUnit_of_dvd (S:=R) (10:ℤ) (r:=2) (by norm_num)
  simpa using h

/-- Actual localization produces the unit required by the finite projection. -/
def parameterUnit (m : ℕ) : Rˣ := (five_unit (R:=R) |>.pow (2*m)).unit
lemma parameterUnit_value (m : ℕ) : (↑(parameterUnit (R:=R) m):R)=5^(2*m) :=
  IsUnit.unit_spec _

theorem localized_packet_primitive (m : ℕ) :
    Petri_branch.rowMinorIdeal
      (canonicalEvaluation (5^(2*m):R) (parameterUnit m))=⊤ ∧
    Petri_branch.rowMinorIdeal
      (quadraticEvaluation (5^(2*m):R) (parameterUnit m))=⊤ := by
  exact ⟨canonical_full_content _ _,quadratic_full_content _ _ two_unit⟩

end ArithCoh.Parshin.PetriTraceDuality
