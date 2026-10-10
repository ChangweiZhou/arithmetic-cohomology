import RequestProject.Parshin.PicardInvariantNormalization.SplitNormality
import Mathlib.RingTheory.GradedAlgebra.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
variable {I S : Type*} [AddMonoid I] [DecidableEq I] [CommRing S]
    (G : I → AddSubgroup S) [GradedRing G]

/-- The degree-zero subring of the actually supplied internal grading. -/
def zeroSubring : Subring S where
  carrier := {x | x ∈ G 0}
  zero_mem' := (G 0).zero_mem
  one_mem' := by
    change (1:S) ∈ G 0
    exact SetLike.one_mem_graded G
  add_mem' := (G 0).add_mem
  neg_mem' := (G 0).neg_mem
  mul_mem' := by
    intro x y hx hy
    change x ∈ G 0 at hx
    change y ∈ G 0 at hy
    change x*y ∈ G 0
    simpa using SetLike.mul_mem_graded hx hy

/-- Actual degree-zero projection, linear over the zero subring. -/
def zeroProjection : S →ₗ[zeroSubring G] zeroSubring G where
  toFun x := ⟨(DirectSum.decompose G x 0 : S), (DirectSum.decompose G x 0).property⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    simp [DirectSum.decompose_add]
  map_smul' := by
    intro a x
    apply Subtype.ext
    change (DirectSum.decompose G ((a : S)*x) 0 : S) =
      (a : S)*(DirectSum.decompose G x 0 : S)
    exact DirectSum.coe_decompose_mul_of_left_mem_zero G a.property

lemma zeroProjection_retract (a : zeroSubring G) :
    zeroProjection G (algebraMap (zeroSubring G) S a) = a := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same G a.property

/-- Degree-zero normality for an internal grading of a normal domain.
This works for Z/n gradings in residue characteristic dividing n. -/
theorem zeroSubring_normal [IsDomain S] [IsIntegrallyClosed S] :
    IsIntegrallyClosed (zeroSubring G) :=
  normal_of_linear_retraction (zeroProjection G) (zeroProjection_retract G)
end ArithCoh.Parshin.PicardInvariantNormalization
