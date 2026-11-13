module

public import RequestProject.PNSerreDuality.GradedComplex
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Quasi-isomorphisms of K-projective complexes and their shifted duals

* `exists_homotopyEquiv_of_quasiIso`: a quasi-isomorphism between K-projective cochain complexes
  (for instance bounded above complexes of projectives, Mathlib's `isKProjective_of_projective`) is
  the underlying map of a homotopy equivalence. The proof uses Mathlib's bijection between
  homotopy classes of maps out of a K-projective complex and maps in the derived category.
* `dualCxMap_quasiIso`: hence the `N`-shifted linear dual of such a quasi-isomorphism is a
  quasi-isomorphism (the dual transports homotopy equivalences, `dualCxHomotopyEquiv`).
-/

@[expose] public section
noncomputable section

open CategoryTheory DerivedCategory

namespace ArithCoh.PNSerre

section General

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **A quasi-isomorphism of K-projective complexes is a homotopy equivalence.** -/
theorem exists_homotopyEquiv_of_quasiIso [HasDerivedCategory.{w} C] {K L : CochainComplex C ℤ}
    [K.IsKProjective] [L.IsKProjective] (u : K ⟶ L) [QuasiIso u] :
    ∃ e : HomotopyEquiv K L, e.hom = u := by
  set qu := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map u with hqu
  have hnat : Qh.map qu = (quotientCompQhIso C).hom.app K ≫ Q.map u ≫
      (quotientCompQhIso C).inv.app L := by
    have := (quotientCompQhIso C).hom.naturality u
    simp only [Functor.comp_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map qu) := by
    rw [hnat]
    infer_instance
  obtain ⟨v', hv'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)).2 (inv (Qh.map qu))
  obtain ⟨v, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective v'
  refine ⟨{ hom := u, inv := v
            homotopyHomInvId := HomotopyCategory.homotopyOfEq _ _ ?_
            homotopyInvHomId := HomotopyCategory.homotopyOfEq _ _ ?_ }, rfl⟩
  · apply (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)).1
    rw [Functor.map_comp, Functor.map_comp, ← hqu, hv', CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, IsIso.hom_inv_id]
  · apply (CochainComplex.IsKProjective.Qh_map_bijective L
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L)).1
    rw [Functor.map_comp, Functor.map_comp, ← hqu, hv', CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, IsIso.inv_hom_id]

end General

variable {R : Type} [CommRing R]

/-- **The shifted dual of a quasi-isomorphism of K-projective complexes is a quasi-isomorphism.** -/
theorem dualCxMap_quasiIso {K L : CochainComplex (ModuleCat.{0} R) ℤ} [K.IsKProjective]
    [L.IsKProjective] (u : K ⟶ L) [QuasiIso u] (N : ℤ) :
    QuasiIso (dualCxMap (N := N) u) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_quasiIso u
  have := (dualCxHomotopyEquiv (N := N) e).quasiIso_hom
  change QuasiIso (dualCxMap e.hom) at this
  rwa [he] at this

end ArithCoh.PNSerre
