import RequestProject.Parshin.DivisorCuspEscape.HyperellipticV2
import RequestProject.Parshin.DivisorCuspEscape.BranchBezoutV2
import RequestProject.Parshin.DivisorCuspEscape.HyperellipticV3
import RequestProject.Parshin.DivisorCuspEscape.BranchBezoutV3
import RequestProject.Parshin.DivisorCuspEscape.HyperellipticV4
import RequestProject.Parshin.DivisorCuspEscape.BranchBezoutV4
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.BranchIdentification
variable {K : Type*} [Field K] [CharZero K]

def branch2 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV2.Gjet0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV2.Gjet1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV2.Gjet2 q i)*Polynomial.X^2 + Polynomial.C (HyperellipticV2.Gjet3 q i)*Polynomial.X^3 + Polynomial.C (HyperellipticV2.Gjet4 q i)*Polynomial.X^4
def projection2 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV2.H0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV2.H1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV2.H2 q i)*Polynomial.X^2
theorem branch2_identification (q i : K) : branch2 q i=BranchBezoutV2.derivativeBranchPolynomial q i := by
  unfold branch2 BranchBezoutV2.derivativeBranchPolynomial HyperellipticV2.Gjet0 HyperellipticV2.Gjet1 HyperellipticV2.Gjet2 HyperellipticV2.Gjet3 HyperellipticV2.Gjet4
  simp
theorem projection2_identification (q i : K) : projection2 q i=BranchBezoutV2.projectionOtherPolynomial q i := by
  unfold projection2 BranchBezoutV2.projectionOtherPolynomial HyperellipticV2.H0 HyperellipticV2.H1 HyperellipticV2.H2
  simp
theorem actual_branch2_separable (q i : K) (hi : i^2 = -1) (hv : 7*q^2+8*q-8=0) :
    (branch2 q i).Separable := by
  rw [branch2_identification]
  exact BranchBezoutV2.branch_separable q i hi (by linear_combination hv)
theorem actual_branch2_projection_coprime (q i : K) (hi : i^2 = -1) (hv : 7*q^2+8*q-8=0) :
    IsCoprime (branch2 q i) (projection2 q i) := by
  rw [branch2_identification,projection2_identification]
  exact BranchBezoutV2.projection_coprime q i hi (by linear_combination hv)

def branch3 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV3.Gjet0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV3.Gjet1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV3.Gjet2 q i)*Polynomial.X^2 + Polynomial.C (HyperellipticV3.Gjet3 q i)*Polynomial.X^3 + Polynomial.C (HyperellipticV3.Gjet4 q i)*Polynomial.X^4
def projection3 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV3.H0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV3.H1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV3.H2 q i)*Polynomial.X^2
theorem branch3_identification (q i : K) : branch3 q i=BranchBezoutV3.derivativeBranchPolynomial q i := by
  unfold branch3 BranchBezoutV3.derivativeBranchPolynomial HyperellipticV3.Gjet0 HyperellipticV3.Gjet1 HyperellipticV3.Gjet2 HyperellipticV3.Gjet3 HyperellipticV3.Gjet4
  simp
theorem projection3_identification (q i : K) : projection3 q i=BranchBezoutV3.projectionOtherPolynomial q i := by
  unfold projection3 BranchBezoutV3.projectionOtherPolynomial HyperellipticV3.H0 HyperellipticV3.H1 HyperellipticV3.H2
  simp
theorem actual_branch3_separable (q i : K) (hi : i^2 = -1) (hv : q^3+8*q^2+10*q+12=0) :
    (branch3 q i).Separable := by
  rw [branch3_identification]
  exact BranchBezoutV3.branch_separable q i hi (by linear_combination hv)
theorem actual_branch3_projection_coprime (q i : K) (hi : i^2 = -1) (hv : q^3+8*q^2+10*q+12=0) :
    IsCoprime (branch3 q i) (projection3 q i) := by
  rw [branch3_identification,projection3_identification]
  exact BranchBezoutV3.projection_coprime q i hi (by linear_combination hv)

def branch4 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV4.Gjet0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV4.Gjet1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV4.Gjet2 q i)*Polynomial.X^2 + Polynomial.C (HyperellipticV4.Gjet3 q i)*Polynomial.X^3 + Polynomial.C (HyperellipticV4.Gjet4 q i)*Polynomial.X^4
def projection4 (q i : K) : Polynomial K := Polynomial.C (HyperellipticV4.H0 q i)*Polynomial.X^0 + Polynomial.C (HyperellipticV4.H1 q i)*Polynomial.X^1 + Polynomial.C (HyperellipticV4.H2 q i)*Polynomial.X^2
theorem branch4_identification (q i : K) : branch4 q i=BranchBezoutV4.derivativeBranchPolynomial q i := by
  unfold branch4 BranchBezoutV4.derivativeBranchPolynomial HyperellipticV4.Gjet0 HyperellipticV4.Gjet1 HyperellipticV4.Gjet2 HyperellipticV4.Gjet3 HyperellipticV4.Gjet4
  simp
theorem projection4_identification (q i : K) : projection4 q i=BranchBezoutV4.projectionOtherPolynomial q i := by
  unfold projection4 BranchBezoutV4.projectionOtherPolynomial HyperellipticV4.H0 HyperellipticV4.H1 HyperellipticV4.H2
  simp
theorem actual_branch4_separable (q i : K) (hi : i^2 = -1) (hv : q^4+2*q^2-4*q+2=0) :
    (branch4 q i).Separable := by
  rw [branch4_identification]
  exact BranchBezoutV4.branch_separable q i hi (by linear_combination hv)
theorem actual_branch4_projection_coprime (q i : K) (hi : i^2 = -1) (hv : q^4+2*q^2-4*q+2=0) :
    IsCoprime (branch4 q i) (projection4 q i) := by
  rw [branch4_identification,projection4_identification]
  exact BranchBezoutV4.projection_coprime q i hi (by linear_combination hv)
end ArithCoh.Parshin.DivisorCuspEscape.BranchIdentification
