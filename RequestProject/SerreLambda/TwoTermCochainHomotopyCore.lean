module

public import RequestProject.SerreLambda.TwoTermComparisonCore

/-! Original actual homotopy extraction into the two-term interface. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

section Homotopies
variable {R : Type} [CommRing R]
  {P0 P1 Q0 Q1 : Type} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The literal degree-one-to-zero component of a genuine cochain homotopy. -/
def twoTermHomotopyOfCochainHomotopy
    {f g : twoTermCochain dP ⟶ twoTermCochain dQ} (H : Homotopy f g) :
    TwoTermHomotopy (twoTermHomOfCochainMap f) (twoTermHomOfCochainMap g) where
  h := (H.hom 1 0).hom
  h0 := by
    have h := H.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      prevD_eq_zero _ 0 (by simp), add_zero, twoTermCochain_d_zero] at h
    apply sub_eq_iff_eq_add.mpr
    simpa only [twoTermHomOfCochainMap, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] using congrArg (fun m => m.hom) h
  h1 := by
    have h := H.comm 1
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
      twoTermCochain_d_succ, zero_comp, zero_add, twoTermCochain_d_zero] at h
    apply sub_eq_iff_eq_add.mpr
    simpa only [twoTermHomOfCochainMap, ModuleCat.hom_add,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] using congrArg (fun m => m.hom) h

/-- Full faithfulness of the literal translation also reflects actual homotopies. -/
def twoTermMapOfExtension_homotopy (c : ℤ)
    {f g : (twoTermCochain dP).extend (ComplexShape.embeddingUpIntGE c) ⟶
      (twoTermCochain dQ).extend (ComplexShape.embeddingUpIntGE c)} (H : Homotopy f g) :
    Homotopy (twoTermMapOfExtension c f) (twoTermMapOfExtension c g) :=
  Homotopy.ofExtend (show Homotopy
    (HomologicalComplex.extendMap (twoTermMapOfExtension c f) (ComplexShape.embeddingUpIntGE c))
    (HomologicalComplex.extendMap (twoTermMapOfExtension c g) (ComplexShape.embeddingUpIntGE c)) by
      simpa only [twoTermMapOfExtension_map] using H)

end Homotopies

end ArithCoh.SerreLambda
