import RequestProject.Parshin.Petri_branch.Evaluation

set_option autoImplicit false
namespace ArithCoh.Parshin.Petri_branch
variable {R : Type*} [CommRing R]

/-- The inverse fibre at c factors over the quadratic residue extension.
No split points over the original coefficient ring are assumed. -/
theorem inverse_fibre_factorization (c x : R) (hc : c^2=2) (h5 : (5:R)=0) :
    c*x^2-x-c=c*(x-c)*(x-2*c) := by
  linear_combination (3*x-2*c)*hc+(x-c)*h5

/-- Both inverse-fibre points avoid the octic branch locus in characteristic 5. -/
theorem inverse_fibre_octic_values (c : R) (hc : c^2=2) (h5 : (5:R)=0) :
    c^8+c^4+1=1 ∧ (2*c)^8+(2*c)^4+1=1 := by
  constructor
  · linear_combination (c^6+2*c^4+4*c^2+8+c^2+2)*hc+4*h5
  · linear_combination (256*(c^6+2*c^4+4*c^2+8)+16*(c^2+2))*hc+832*h5

end ArithCoh.Parshin.Petri_branch
