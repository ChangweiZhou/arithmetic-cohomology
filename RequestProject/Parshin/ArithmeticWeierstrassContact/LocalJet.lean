import RequestProject.Parshin.ArithmeticWeierstrassContact.Polynomial
import RequestProject.Parshin.PetriWronskianBoundary.PrincipalParts
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ArithmeticWeierstrassContact
open PowerSeries
open PetriWronskianBoundary
/-- The first two coefficients obtained from 2y dy=F'(x) dx,
F'(0)=24 and F''(0)=-100. These are local coefficient series,
not a declaration that global canonical sections have been constructed. -/
def alphaJet (r : ℚ) : PowerSeries ℚ := C (1/12)+C (25*r/864)*X
def betaJet (r : ℚ) : PowerSeries ℚ := C (r/144)*X
lemma local_chain_rule (r : ℚ) :
    (2/(24:ℚ)=1/12) ∧
    (-2*(-100)/(24:ℚ)^2*(2*r/24)=25*r/864) ∧
    ((2*r/24)*(2/(24:ℚ))=r/144) := by
  constructor
  · norm_num
  constructor <;> ring
lemma alphaJet_from_equation (r : ℚ) : alphaJet r =
    C (2/(branchPolynomial r).derivative.eval 0)+
    C (-2*(branchPolynomial r).derivative.derivative.eval 0 /
      ((branchPolynomial r).derivative.eval 0)^2 *
      (2*r/(branchPolynomial r).derivative.eval 0))*X := by
  rw [derivative_at_mark,second_derivative_at_mark]
  unfold alphaJet
  have h : (-2:ℚ)*(-100)/24^2*(2*r/24)=25*r/864 := by ring
  rw [h]
  norm_num
lemma jet_matrix (r : ℚ) :
    principalPartMatrix (alphaJet r) (betaJet r) =
      !![(1/12:ℚ),0;25*r/864,r/144] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principalPartMatrix,alphaJet,betaJet]
lemma wronskian_value (r : ℚ) : wronskian (alphaJet r) (betaJet r)=r/1728 := by
  simp [wronskian,alphaJet,betaJet]
  ring
lemma differential_wronskian (r d : ℚ) (hd : d≠0) :
    (2/d)^3*r=8*r/d^3 := by ring
end ArithCoh.Parshin.ArithmeticWeierstrassContact
