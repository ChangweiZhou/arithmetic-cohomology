module

public import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore
public import Mathlib.Algebra.Module.Projective

/-!
# Original integral exact-row splitting and native quotient coherence

The splitting is chosen from quotient projectivity. It is not canonical,
but its composite with the original quotient projection is canonical.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

namespace ExactRow
variable (E : ExactRow R A B C)

abbrev Section := { s : C →ₗ[R] B // E.q ∘ₗ s = LinearMap.id }

/-- This is a section over the integral ring, not just over its fraction field. -/
def chooseSection [Module.Projective R C] : E.Section :=
  ⟨Classical.choose (Module.projective_lifting_property E.q LinearMap.id E.surjective),
    Classical.choose_spec (Module.projective_lifting_property E.q LinearMap.id E.surjective)⟩

def split (s : E.Section) : (A × C) ≃ₗ[R] B :=
  ((E.exact.splitSurjectiveEquiv E.injective) s).1.symm

@[simp] theorem split_apply (s : E.Section) (a : A) (c : C) :
    E.split s (a, c) = E.i a + s.1 c := rfl

@[simp] theorem quotient_split (s : E.Section) (z : A × C) :
    E.q (E.split s z) = z.2 := by
  change E.q (E.i z.1 + s.1 z.2) = z.2
  rw [map_add, E.exact.apply_apply_eq_zero, zero_add]
  exact LinearMap.congr_fun s.2 z.2

@[simp] theorem split_symm_snd (s : E.Section) (b : B) :
    ((E.split s).symm b).2 = E.q b := by
  rw [← E.quotient_split s, LinearEquiv.apply_symm_apply]

/-- The checked native image-quotient map sends any original split
coordinate to its quotient factor, independently of the chosen section. -/
@[simp] theorem imageQuotientEquiv_mk_split (s : E.Section) (z : A × C) :
    E.imageQuotientEquiv ((LinearMap.range E.i).mkQ (E.split s z)) = z.2 := by
  rw [E.imageQuotientEquiv_mk, E.quotient_split]

end ExactRow
end ArithCoh.DRR.InsertionMaps
