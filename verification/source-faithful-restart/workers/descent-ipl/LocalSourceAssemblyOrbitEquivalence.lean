import ActualOrbitTransport
import Mathlib.CategoryTheory.Equivalence

/-!
# Actual all-cover transport is an equivalence

This completes the concrete cover transport already used by the source
field-pair construction. Every actual open subgroup and every equivariant
map is retained. No new cover category or replacement group is introduced.
The statement holds for the full original topological group isomorphism,
not only a chosen field-automorphism subgroup.
UNVERIFIED draft; no compiler has run for this module.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyOrbitEquivalence

open CategoryTheory Iut.Frobenioid
open ActualOrbitTransport

variable {G H : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] (sigma : G ≃ₜ* H)

/-- The inverse on actual covering arrows between the transported objects. -/
def unmap {A B : OrbitObj G} (f : object sigma A ⟶ object sigma B) : A ⟶ B where
  toFun x := (quotientEquiv sigma B).symm (f.toFun (quotientEquiv sigma A x))
  map_smul g x := by
    rw [quotientEquiv_smul, f.map_smul, quotientEquiv_symm_smul,
      sigma.symm_apply_apply]

theorem map_unmap {A B : OrbitObj G} (f : object sigma A ⟶ object sigma B) :
    (ActualOrbitTransport.functor sigma).map (unmap sigma f) = f := by
  apply OrbitHom.ext
  funext x
  change quotientEquiv sigma B ((quotientEquiv sigma B).symm
    (f.toFun (quotientEquiv sigma A ((quotientEquiv sigma A).symm x)))) = f.toFun x
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem unmap_map {A B : OrbitObj G} (f : A ⟶ B) :
    unmap sigma ((ActualOrbitTransport.functor sigma).map f) = f := by
  apply OrbitHom.ext
  funext x
  change (quotientEquiv sigma B).symm (quotientEquiv sigma B
    (f.toFun ((quotientEquiv sigma A).symm (quotientEquiv sigma A x)))) = f.toFun x
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

instance full : (ActualOrbitTransport.functor sigma).Full where
  map_surjective f := ⟨unmap sigma f, map_unmap sigma f⟩

instance faithful : (ActualOrbitTransport.functor sigma).Faithful where
  map_injective {X Y} {f g} h := by
    have he := congrArg (unmap sigma) h
    simpa only [unmap_map] using he

private theorem object_eq_of_subgroup_eq {A B : OrbitObj H} (h : A.H = B.H) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Objectwise inverse transport uses the original inverse group map; the
open-subgroup equality is proved rather than an essential-surjectivity input. -/
theorem object_inverse (B : OrbitObj H) : object sigma (object sigma.symm B) = B := by
  apply object_eq_of_subgroup_eq
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    change sigma (sigma.symm z) ∈ B.H
    rw [sigma.apply_symm_apply]
    exact hz
  · intro hy
    exact ⟨sigma.symm y, ⟨y, hy, rfl⟩, sigma.apply_symm_apply y⟩

instance essSurj : (ActualOrbitTransport.functor sigma).EssSurj :=
  (ActualOrbitTransport.functor sigma).essSurj_of_surj
    (fun B => ⟨object sigma.symm B, object_inverse sigma B⟩)

instance isEquivalence : (ActualOrbitTransport.functor sigma).IsEquivalence where

/-- Equivalence on the ENTIRE actual open-cover category and all arrows. -/
def equivalence : OrbitObj G ≌ OrbitObj H :=
  (ActualOrbitTransport.functor sigma).asEquivalence

end Iut.SourceFaithful.LocalSourceAssemblyOrbitEquivalence

#print axioms Iut.SourceFaithful.LocalSourceAssemblyOrbitEquivalence.unmap
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOrbitEquivalence.object_inverse
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOrbitEquivalence.equivalence
