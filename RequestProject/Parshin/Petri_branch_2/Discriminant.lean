import RequestProject.Parshin.Petri_branch_2.FibreAlgebras
import RequestProject.Parshin.IterationForty.QuarticAlgebra
import RequestProject.Parshin.IterationFortyOneB.ThreeAdicDiscriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

def branchFactor (a b : R) : R := (a+1)*b^2+(2*a+1)*(b^4+1)

lemma fibrePolynomial_as_quartic (a b : R) (l : Rˣ) :
    fibrePolynomial a b l=IterationForty.quartic
      (-2*(a+1)*b*(↑(l⁻¹):R)) 0 (fibreConstant a b*(↑(l⁻¹):R)) := by
  simp [fibrePolynomial,IterationForty.quartic]

theorem actual_fibre_discriminant (a b : R) (l : Rˣ) :
    (fibrePolynomial a b l).discr=
      IterationForty.quarticDiscriminant (-2*(a+1)*b*(↑(l⁻¹):R)) 0
        (fibreConstant a b*(↑(l⁻¹):R)) := by
  rw [fibrePolynomial_as_quartic,IterationForty.quartic_discriminant]

/-- Discriminant of the actual monic special fibre polynomial. -/
def specialPolynomial (b : R) : R[X] :=
  IterationForty.quartic (-4*b) 0 (-(b^2-1)^2)

theorem special_discriminant (b : R) :
    (specialPolynomial b).discr=-256*(b^2-1)^2*(b^2+1)^4 := by
  rw [specialPolynomial,IterationForty.quartic_discriminant]
  unfold IterationForty.quarticDiscriminant
  ring

theorem fixed_fibre_discriminants :
    (specialPolynomial (0:R)).discr=-256 ∧
    (specialPolynomial (2:R)).discr=-1440000 ∧
    (specialPolynomial (3:R)).discr=-163840000 := by
  simp only [special_discriminant]
  norm_num

theorem branch_factors_two (a : R) :
    fibreConstant a 2=21*a+4 ∧ branchFactor a 2=38*a+21 := by
  constructor <;> simp only [fibreConstant,branchFactor] <;> ring

theorem branch_factors_three (a : R) :
    fibreConstant a 3=91*a+9 ∧ branchFactor a 3=173*a+91 := by
  constructor <;> simp only [fibreConstant,branchFactor] <;> ring

section Field
variable {K : Type*} [Field K]
/-- The raw expression is scaled from the monic quotient discriminant;
this statement does not silently replace the nonmonic polynomial's discriminant. -/
theorem scaled_generic_discriminant (a b : K) (l : Kˣ) (hl : (↑l:K)=2*a+1) :
    (↑l:K)^6*(fibrePolynomial a b l).discr=
      256*a^2*(2*a+1)*fibreConstant a b*(branchFactor a b)^2 := by
  rw [actual_fibre_discriminant]
  unfold IterationForty.quarticDiscriminant fibreConstant branchFactor
  rw [Units.val_inv_eq_inv_val,hl]
  have hn : 2*a+1 ≠ 0 := by rw [←hl]; exact l.ne_zero
  field_simp
  ring
end Field

/-- A ramified evaluation fibre can occur away from the listed curve factors. -/
theorem parasitic_prime_certificate :
    fibreConstant (25:ℤ) 2=23^2 ∧
    ¬(23:ℤ) ∣ 25-1 ∧ ¬(23:ℤ) ∣ 3*25+1 ∧
    ¬(23:ℤ) ∣ 2*25+1 ∧ ¬(23:ℤ) ∣ 5*25+3 := by
  norm_num [fibreConstant]

end ArithCoh.Parshin.Petri_branch_2
