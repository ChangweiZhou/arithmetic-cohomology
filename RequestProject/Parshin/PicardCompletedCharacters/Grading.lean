import RequestProject.Parshin.PicardCompletedCharacters.Multiplication
import Mathlib.RingTheory.GradedAlgebra.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open PicardToricIntegration
variable {R : Type*} [CommRing R]
local instance gradingSelfAction (s : R) : MulAction (SeriesNode s) (SeriesNode s) := Monoid.toMulAction _
local instance gradingSelfModule (s : R) : Module (SeriesNode s) (SeriesNode s) := Semiring.toModule

def component (s : R) (k : ZMod 3) : AddSubgroup (SeriesNode s) where
  carrier := {x | projection s k x = x}
  zero_mem' := map_zero _
  add_mem' := by intro x y hx hy; change projection s k (x+y)=x+y; rw [map_add,hx,hy]
  neg_mem' := by intro x hx; change projection s k (-x) = -x; rw [map_neg,hx]
lemma component_mem (s : R) (k : ZMod 3) (x : SeriesNode s) :
    x ∈ component s k ↔ projection s k x = x := Iff.rfl

def componentProjection (s : R) (k : ZMod 3) : SeriesNode s →+ component s k :=
  (projection s k).codRestrict (component s k) (fun x => by
    change projection s k (projection s k x) = projection s k x
    simp only [projection_twice,ite_true])
def decomposeHom (s : R) : SeriesNode s →+ DirectSum (ZMod 3) (fun k => component s k) where
  toFun x := ∑ k, DirectSum.of (fun k => component s k) k (componentProjection s k x)
  map_zero' := by simp only [map_zero,Finset.sum_const_zero]
  map_add' x y := by simp only [map_add,Finset.sum_add_distrib]
lemma decomposeHom_apply (s : R) (x : SeriesNode s) :
    decomposeHom s x = ∑ k, DirectSum.of (fun k => component s k) k (componentProjection s k x) := rfl

instance completedGrading (s : R) : GradedRing (component s) where
  one_mem := by
    change projection s 0 1 = 1
    simpa only [map_one,ite_true] using projection_base s 0 1
  mul_mem := by
    intro i j x y hx hy
    exact projection_mul_fixed s i j x y hx hy
  decompose' := decomposeHom s
  left_inv := by
    intro x
    rw [decomposeHom_apply,map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact projection_sum s x
  right_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero =>
      rw [(DirectSum.coeAddMonoidHom (component s)).map_zero,(decomposeHom s).map_zero]
    | add x y hx hy =>
      rw [(DirectSum.coeAddMonoidHom (component s)).map_add,(decomposeHom s).map_add,hx,hy]
    | of k x =>
      rw [DirectSum.coeAddMonoidHom_of,decomposeHom_apply]
      rw [Finset.sum_eq_single k]
      · congr 1
        apply Subtype.ext
        exact x.property
      · intro j _ hj
        have hp : projection s j (x : SeriesNode s) = 0 := by
          have hh := congrArg (projection s j) x.property.symm
          rw [projection_twice,if_neg (Ne.symm hj)] at hh
          exact hh
        have he : componentProjection s j (x : SeriesNode s) = 0 := Subtype.ext hp
        rw [he,(DirectSum.of (fun k => component s k) j).map_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ k))
end ArithCoh.Parshin.PicardCompletedCharacters
