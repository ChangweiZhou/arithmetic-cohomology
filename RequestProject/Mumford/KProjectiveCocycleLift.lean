module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Actual cocycles lift through a quasi-isomorphism from a K-projective source,
with an explicit cochain correction. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex DerivedCategory

namespace ArithCoh.Mumford.KProjectiveCocycleLift

variable {R : Type} [CommRing R]
  {Q P A : CochainComplex (ModuleCat.{0} R) ℤ}
  (a : P ⟶ A) [QuasiIso a] [Q.IsKProjective]

/-- An actual chain map lifts up to an actual homotopy. -/
theorem exists_chainMapLift (κ : Q ⟶ A) :
    ∃ τ : Q ⟶ P, Nonempty (Homotopy (τ ≫ a) κ) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  have he : Qh.map (q.map a) =
      (quotientCompQhIso (ModuleCat R)).hom.app P ≫ DerivedCategory.Q.map a ≫
        (quotientCompQhIso (ModuleCat R)).inv.app A := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality a
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map (q.map a)) := by rw [he]; infer_instance
  obtain ⟨τ', hτ'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective
    Q (q.obj P)).surjective (Qh.map (q.map κ) ≫ inv (Qh.map (q.map a)))
  obtain ⟨τ, rfl⟩ := q.map_surjective τ'
  refine ⟨τ, ⟨?_⟩⟩
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective Q (q.obj A)).injective
  simp only [Functor.map_comp]
  rw [hτ', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

open CochainComplex.HomComplex

/-- The correction is a genuine cochain in the original target complex; no
surjectivity of the chosen quasi-isomorphism on individual terms is required. -/
theorem exists_cocycleLift (n m : ℤ) (hm : m + 1 = n) (κ : Cocycle Q A n) :
    ∃ (τ : Cocycle Q P n) (h : Cochain Q A m),
      δ m n h = (κ - τ.postcomp a : Cocycle Q A n) := by
  obtain ⟨τ', ⟨hτ'⟩⟩ := exists_chainMapLift (a⟦n⟧') (Cocycle.equivHomShift.symm κ)
  let τ : Cocycle Q P n := Cocycle.equivHomShift τ'
  have hc : CohomologyClass.mk (κ - τ.postcomp a) = 0 := by
    apply (CohomologyClass.toHom_bijective Q A n).injective
    simp only [CohomologyClass.mk_sub, map_sub, map_zero,
      CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_postcomp,
      τ, AddEquiv.symm_apply_apply]
    rw [← HomotopyCategory.eq_of_homotopy _ _ hτ', sub_self]
  obtain ⟨h, hh⟩ := (mem_coboundaries_iff (κ - τ.postcomp a) m hm).mp
    ((CohomologyClass.mk_eq_zero_iff _).mp hc)
  exact ⟨τ, h, hh⟩

/-- The degree-one form used to construct a finite model of a geometric extension. -/
theorem exists_extensionCocycleLift (κ : Cocycle Q A 1) :
    ∃ (τ : Cocycle Q P 1) (h : Cochain Q A 0),
      δ 0 1 h = (κ - τ.postcomp a : Cocycle Q A 1) :=
  exists_cocycleLift a 1 0 rfl κ

end ArithCoh.Mumford.KProjectiveCocycleLift
