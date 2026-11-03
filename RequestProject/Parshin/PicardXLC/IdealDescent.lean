import RequestProject.Parshin.PicardXLC.PolynomialDerivation
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLC
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- The node/cover relations together with explicit inverses of E and C.
This is a polynomial quotient presentation, not an asserted normalization. -/
def tangentRelations (alpha beta s : R) : Fin 8 → TangentPolynomial R :=
  ![X 0*nodeC alpha beta^2-X 3^3,
    X 1-nodeC alpha beta^2*X 4^3,
    X 2*nodeC alpha beta-X 3^2,X 3*X 4-C s,
    X 0*X 1-C (s^3),X 2^3-X 0^2*nodeC alpha beta,
    nodeE alpha beta*X 5-1,nodeC alpha beta*X 6-1]

def tangentMultipliers (alpha beta : R) : Fin 8 → TangentPolynomial R :=
  ![3*nodeE alpha beta,-3*nodeC alpha beta,2*nodeE alpha beta,0,0,
    3*(2*nodeC alpha beta+nodeM alpha beta),
    -X 5*coreDerivation alpha beta (nodeE alpha beta),
    -3*X 6*nodeC alpha beta*nodeM alpha beta]

lemma tangent_relation_derivative (alpha beta s : R) (i : Fin 8) :
    polynomialTangent alpha beta (tangentRelations alpha beta s i)=
      tangentMultipliers alpha beta i*tangentRelations alpha beta s i := by
  fin_cases i <;>
    simp [tangentRelations,tangentMultipliers,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,polynomial_tangent_C,polynomial_tangent_E,
      polynomial_tangent_X,tangentWeights] <;>
    (try simp only [nodeE]) <;> ring

def tangentIdeal (alpha beta s : R) : Ideal (TangentPolynomial R) :=
  Ideal.span (Set.range (tangentRelations alpha beta s))

/-- Preservation of the entire defining ideal, not only its generators. -/
theorem tangent_ideal_preserved (alpha beta s : R) (p : TangentPolynomial R)
    (hp : p∈tangentIdeal alpha beta s) :
    polynomialTangent alpha beta p∈tangentIdeal alpha beta s := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    rw [tangent_relation_derivative]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  | zero => simpa using (tangentIdeal alpha beta s).zero_mem
  | add p q hp hq ihp ihq =>
    rw [map_add]
    exact (tangentIdeal alpha beta s).add_mem ihp ihq
  | smul a p hp ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (tangentIdeal alpha beta s).add_mem
      ((tangentIdeal alpha beta s).mul_mem_left a ih)
      ((tangentIdeal alpha beta s).mul_mem_right _ hp)

abbrev LocalizedNode (alpha beta s : R) := TangentPolynomial R ⧸ tangentIdeal alpha beta s

lemma tangent_kernel_preserved (alpha beta s : R) (p : TangentPolynomial R)
    (hp : Ideal.Quotient.mk (tangentIdeal alpha beta s) p=0) :
    Ideal.Quotient.mk (tangentIdeal alpha beta s) (polynomialTangent alpha beta p)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact tangent_ideal_preserved alpha beta s p (Ideal.Quotient.eq_zero_iff_mem.mp hp)

/-- A genuine relative derivation of the actual quotient algebra. -/
def quotientScaledTangent (alpha beta s : R) :
    Derivation R (LocalizedNode alpha beta s) (LocalizedNode alpha beta s) :=
  Derivation.liftOfSurjective (f:=Ideal.Quotient.mkₐ R (tangentIdeal alpha beta s))
    (Ideal.Quotient.mkₐ_surjective R _) (tangent_kernel_preserved alpha beta s)

def nodeCoordinate (alpha beta s : R) (i : Fin 7) : LocalizedNode alpha beta s :=
  Ideal.Quotient.mk _ (X i)

/-- Dividing the scaled derivation by E is multiplication by its explicit inverse. -/
def quotientTangent (alpha beta s : R) :
    Derivation R (LocalizedNode alpha beta s) (LocalizedNode alpha beta s) :=
  { toFun := fun a => nodeCoordinate alpha beta s 5*quotientScaledTangent alpha beta s a
    map_add' := fun a b => by rw [map_add,mul_add]
    map_smul' := fun r a => by
      rw [Derivation.map_smul]
      simp only [Algebra.smul_def,RingHom.id_apply]
      ring
    map_one_eq_zero' := by
      change nodeCoordinate alpha beta s 5*quotientScaledTangent alpha beta s 1=0
      rw [Derivation.map_one_eq_zero,mul_zero]
    leibniz' := fun a b => by
      change nodeCoordinate alpha beta s 5*quotientScaledTangent alpha beta s (a*b)=
        a*(nodeCoordinate alpha beta s 5*quotientScaledTangent alpha beta s b)+
        b*(nodeCoordinate alpha beta s 5*quotientScaledTangent alpha beta s a)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring }

lemma quotient_scaled_apply (alpha beta s : R) (p : TangentPolynomial R) :
    quotientScaledTangent alpha beta s (Ideal.Quotient.mk (tangentIdeal alpha beta s) p)=
      Ideal.Quotient.mk (tangentIdeal alpha beta s) (polynomialTangent alpha beta p) := by
  exact Derivation.liftOfSurjective_apply
    (f:=Ideal.Quotient.mkₐ R (tangentIdeal alpha beta s))
    (Ideal.Quotient.mkₐ_surjective R _) (tangent_kernel_preserved alpha beta s) p

lemma quotient_relation_zero (alpha beta s : R) (i : Fin 8) :
    Ideal.Quotient.mk (tangentIdeal alpha beta s) (tangentRelations alpha beta s i)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

end ArithCoh.Parshin.PicardXLC
