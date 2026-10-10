import RequestProject.Parshin.Petri_branch_2.PluckerPacket
import RequestProject.Parshin.Petri_branch_2.Discriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem selected_discriminants_units (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (h5 : IsUnit (5:R)) :
    IsUnit ((specialPolynomial (0:R)).discr) ∧
    IsUnit ((specialPolynomial (2:R)).discr) ∧
    IsUnit ((specialPolynomial (3:R)).discr) := by
  rcases fixed_fibre_discriminants (R:=R) with ⟨h0,hb,hc⟩
  rw [h0,hb,hc]
  constructor
  · convert (h2.pow 8).neg using 1 <;> norm_num
  constructor
  · convert ((h2.pow 8).mul ((h3.pow 2).mul (h5.pow 4))).neg using 1 <;> norm_num
  · convert ((h2.pow 18).mul (h5.pow 4)).neg using 1 <;> norm_num

/-- The same evaluation content stays primitive even when a fibre discriminant
has parasitic prime factors. No unramifiedness hypothesis is used here. -/
theorem selected_packet_primitive (a : R) (l : Rˣ)
    (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    Petri_branch.rowMinorIdeal (canonicalEvaluation a l)=⊤ ∧
    Petri_branch.rowMinorIdeal (quadraticEvaluation a l)=⊤ := by
  constructor
  · exact canonical_full_content a l h2
  · apply quadratic_full_content a l
    convert (h2.pow 2).mul h3 using 1 <;> norm_num

end ArithCoh.Parshin.Petri_branch_2
