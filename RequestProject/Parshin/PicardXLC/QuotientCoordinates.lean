import RequestProject.Parshin.PicardXLC.IdealDescent
import RequestProject.Parshin.PicardXLC.DifferentialCoefficients

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLC
open MvPolynomial
variable {R : Type*} [CommRing R]

def localCValue (alpha beta s : R) : LocalizedNode alpha beta s :=
  Ideal.Quotient.mk _ (nodeC alpha beta)

def localEValue (alpha beta s : R) : LocalizedNode alpha beta s :=
  Ideal.Quotient.mk _ (nodeE alpha beta)

lemma local_E_inverse (alpha beta s : R) :
    localEValue alpha beta s*nodeCoordinate alpha beta s 5=1 := by
  apply sub_eq_zero.mp
  simpa [tangentRelations,localEValue,nodeCoordinate] using quotient_relation_zero alpha beta s 6

lemma local_C_inverse (alpha beta s : R) :
    localCValue alpha beta s*nodeCoordinate alpha beta s 6=1 := by
  apply sub_eq_zero.mp
  simpa [tangentRelations,localCValue,nodeCoordinate] using quotient_relation_zero alpha beta s 7

def localEUnit (alpha beta s : R) : (LocalizedNode alpha beta s)ˣ where
  val := localEValue alpha beta s
  inv := nodeCoordinate alpha beta s 5
  val_inv := local_E_inverse alpha beta s
  inv_val := by rw [mul_comm];exact local_E_inverse alpha beta s

def localCUnit (alpha beta s : R) : (LocalizedNode alpha beta s)ˣ where
  val := localCValue alpha beta s
  inv := nodeCoordinate alpha beta s 6
  val_inv := local_C_inverse alpha beta s
  inv_val := by rw [mul_comm];exact local_C_inverse alpha beta s

lemma quotient_tangent_X (alpha beta s : R) (i : Fin 7) :
    quotientTangent alpha beta s (nodeCoordinate alpha beta s i)=
      nodeCoordinate alpha beta s 5*
        Ideal.Quotient.mk (tangentIdeal alpha beta s) (tangentWeights alpha beta i) := by
  change nodeCoordinate alpha beta s 5*
    quotientScaledTangent alpha beta s (Ideal.Quotient.mk _ (X i))=_
  rw [quotient_scaled_apply,polynomial_tangent_X]

/-- Exact Euler actions of the actual relative quotient derivation. -/
theorem quotient_tangent_uv (alpha beta s : R) :
    quotientTangent alpha beta s (nodeCoordinate alpha beta s 3)=nodeCoordinate alpha beta s 3 ∧
    quotientTangent alpha beta s (nodeCoordinate alpha beta s 4)= -nodeCoordinate alpha beta s 4 := by
  have he := local_E_inverse alpha beta s
  constructor
  · rw [quotient_tangent_X]
    simp only [tangentWeights,Matrix.cons_val,Matrix.cons_val_zero,map_mul]
    change nodeCoordinate alpha beta s 5*(nodeCoordinate alpha beta s 3*localEValue alpha beta s)=_
    calc
      _=nodeCoordinate alpha beta s 3*(localEValue alpha beta s*nodeCoordinate alpha beta s 5) := by ring
      _=_ := by rw [he,mul_one]
  · rw [quotient_tangent_X]
    simp only [tangentWeights,Matrix.cons_val,Matrix.cons_val_zero,map_neg,map_mul]
    change nodeCoordinate alpha beta s 5*((-nodeCoordinate alpha beta s 4)*localEValue alpha beta s)=_
    calc
      _= -nodeCoordinate alpha beta s 4*(localEValue alpha beta s*nodeCoordinate alpha beta s 5) := by ring
      _=_ := by rw [he,mul_one]

theorem quotient_tangent_base (alpha beta s r : R) :
    quotientTangent alpha beta s (algebraMap R _ r)=0 :=
  (quotientTangent alpha beta s).map_algebraMap r

lemma quotient_node_equations (alpha beta s : R) :
    nodeCoordinate alpha beta s 0*(localCValue alpha beta s)^2=nodeCoordinate alpha beta s 3^3 ∧
    nodeCoordinate alpha beta s 2*localCValue alpha beta s=nodeCoordinate alpha beta s 3^2 ∧
    nodeCoordinate alpha beta s 3*nodeCoordinate alpha beta s 4=algebraMap R _ s := by
  refine ⟨?_,?_,?_⟩
  all_goals apply sub_eq_zero.mp
  · simpa [tangentRelations,localCValue,nodeCoordinate] using quotient_relation_zero alpha beta s 0
  · simpa [tangentRelations,localCValue,nodeCoordinate] using quotient_relation_zero alpha beta s 2
  · simpa [tangentRelations,nodeCoordinate] using quotient_relation_zero alpha beta s 3

/-- The regular-coefficient certificate instantiated in the actual quotient,
with its actual inverse-C and inverse-E units. No dualizing sheaf is stipulated. -/
theorem quotient_regular_coefficients (alpha beta s : R) :
    let z := nodeCoordinate alpha beta s 0
    let y := nodeCoordinate alpha beta s 2
    let u := nodeCoordinate alpha beta s 3
    let v := nodeCoordinate alpha beta s 4
    let c := localCUnit alpha beta s
    let e := localEUnit alpha beta s
    regularCoefficients u v c e 0*(e:LocalizedNode alpha beta s)*y^2=
      3*(algebraMap R _ s)*z*(c:LocalizedNode alpha beta s) ∧
    regularCoefficients u v c e 1*(c:LocalizedNode alpha beta s)*(e:LocalizedNode alpha beta s)*y^2=
      3*z^2*(c:LocalizedNode alpha beta s)^2 ∧
    regularCoefficients u v c e 2*(e:LocalizedNode alpha beta s)*y=
      3*z*(c:LocalizedNode alpha beta s) := by
  obtain ⟨hz,hy,hs⟩ := quotient_node_equations alpha beta s
  exact regular_coefficient_identities _ _ _ _ _ (localCUnit alpha beta s)
    (localEUnit alpha beta s) hz hy hs

end ArithCoh.Parshin.PicardXLC
