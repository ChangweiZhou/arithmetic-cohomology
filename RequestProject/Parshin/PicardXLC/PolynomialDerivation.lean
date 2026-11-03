import RequestProject.Parshin.PicardXLC.Tangent
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLC
open MvPolynomial
variable {R : Type*} [CommRing R]

abbrev TangentPolynomial (R : Type*) [CommRing R] := MvPolynomial (Fin 7) R

def nodeH (alpha beta : R) : TangentPolynomial R := X 0^2+C alpha*X 0+C beta

def nodeC (alpha beta : R) : TangentPolynomial R := (1-X 1^2)*nodeH alpha beta

def nodeM (alpha beta : R) : TangentPolynomial R :=
  X 0*(1-X 1^2)*(2*X 0+C alpha)+2*X 1^2*nodeH alpha beta

def nodeE (alpha beta : R) : TangentPolynomial R := nodeC alpha beta+2*nodeM alpha beta

lemma node_M_partials (alpha beta : R) :
    nodeM alpha beta=X 0*pderiv 0 (nodeC alpha beta)-X 1*pderiv 1 (nodeC alpha beta) := by
  simp [nodeM,nodeC,nodeH,pderiv_mul,pderiv_pow,pderiv_X]
  ring

lemma node_E_expression (alpha beta : R) :
    nodeE alpha beta=(1+3*X 1^2)*nodeH alpha beta+
      2*X 0*(1-X 1^2)*(2*X 0+C alpha) := by
  unfold nodeE nodeM nodeC
  ring

lemma node_E_at_origin (alpha beta : R) : eval (fun _=>0) (nodeE alpha beta)=beta := by
  simp [nodeE,nodeM,nodeC,nodeH]

/-- Scaled vector field delta=E*D. Last variables adjoin inverses of E and C. -/
def coreWeights (alpha beta : R) : Fin 7 → TangentPolynomial R :=
  ![3*X 0*nodeC alpha beta,-3*X 1*nodeC alpha beta,
    X 2*(2*nodeC alpha beta+nodeM alpha beta),X 3*nodeE alpha beta,
    -X 4*nodeE alpha beta,0,0]

def coreDerivation (alpha beta : R) : Derivation R (TangentPolynomial R) (TangentPolynomial R) :=
  mkDerivation R (coreWeights alpha beta)

def tangentWeights (alpha beta : R) : Fin 7 → TangentPolynomial R :=
  ![3*X 0*nodeC alpha beta,-3*X 1*nodeC alpha beta,
    X 2*(2*nodeC alpha beta+nodeM alpha beta),X 3*nodeE alpha beta,
    -X 4*nodeE alpha beta,-X 5^2*coreDerivation alpha beta (nodeE alpha beta),
    -X 6^2*(3*nodeC alpha beta*nodeM alpha beta)]

def polynomialTangent (alpha beta : R) : Derivation R (TangentPolynomial R) (TangentPolynomial R) :=
  mkDerivation R (tangentWeights alpha beta)

lemma polynomial_tangent_X (alpha beta : R) (i : Fin 7) :
    polynomialTangent alpha beta (X i)=tangentWeights alpha beta i := by
  simp [polynomialTangent]

lemma polynomial_tangent_C (alpha beta : R) :
    polynomialTangent alpha beta (nodeC alpha beta)=3*nodeC alpha beta*nodeM alpha beta := by
  simp [nodeC,nodeH,polynomialTangent,tangentWeights,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nodeM]
  ring

lemma polynomial_tangent_E (alpha beta : R) :
    polynomialTangent alpha beta (nodeE alpha beta)=coreDerivation alpha beta (nodeE alpha beta) := by
  have htwo (d : Derivation R (TangentPolynomial R) (TangentPolynomial R)) :
      d (2:TangentPolynomial R)=0 := d.map_natCast 2
  simp only [nodeE,nodeM,nodeC,nodeH,map_add,map_sub,Derivation.leibniz,
    Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,derivation_C,htwo,
    Derivation.map_one_eq_zero,polynomial_tangent_X,coreDerivation,mkDerivation_X,
    tangentWeights,coreWeights,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Matrix.cons_val_fin_one,Nat.reduceSub,zero_mul,mul_zero,
    zero_add,add_zero,zero_sub]

end ArithCoh.Parshin.PicardXLC
