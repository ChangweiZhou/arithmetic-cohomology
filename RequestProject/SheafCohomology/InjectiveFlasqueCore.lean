module

public import RequestProject.SheafCohomology.CechCriterionCore

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.SheafCoh
open CategoryTheory Opposite TopologicalSpace Limits
variable {X : TopCat.{u}}

/-- For `W' ≤ W`, the map `ℤ[W'] ⟶ ℤ[W]` of free abelian sheaves is a monomorphism. -/
instance freeYoneda_map_mono {W W' : Opens X} (h : W' ⟶ W) :
    Mono ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map h) := by
  have : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    refine NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono
    (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)

/-- **Injective abelian sheaves are flasque.** -/
theorem injective_sres_surjective (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [Injective I] {W W' : Opens X} (h : W' ≤ W) : Function.Surjective (sres I h) := by
  intro s
  set ι := (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (homOfLE h)
  set φ := (homEquivSections W' I).symm s
  refine ⟨homEquivSections W I (Injective.factorThru φ ι), ?_⟩
  have hφ : ι ≫ Injective.factorThru φ ι = φ := Injective.comp_factorThru φ ι
  have := congrArg (homEquivSections W' I) hφ
  rw [Equiv.apply_symm_apply, homEquivSections_apply,
    Sheaf.comp_val, NatTrans.comp_app, ConcreteCategory.comp_apply] at this
  rw [← this, homEquivSections_apply]
  erw [freeYoneda_map_gen (homOfLE h)]
  exact (ConcreteCategory.congr_hom ((Injective.factorThru φ ι).val.naturality
    (homOfLE h).op) (gen W)).symm

end ArithCoh.SheafCoh
