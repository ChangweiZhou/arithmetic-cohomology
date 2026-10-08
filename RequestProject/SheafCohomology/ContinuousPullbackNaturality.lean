module

public import RequestProject.SheafCohomology.ContinuousPullback

/-!
# Degree-zero computation for actual continuous pullback

The genuine cross-site map constructed from an actual sheaf evaluation morphism
agrees in degree zero with that morphism on literal sections.  No comparison
isomorphism, GAGA statement, or extra degree-zero compatibility is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

universe w w' v v' u u'

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasExt.{w} C] [HasExt.{w'} D]

/-- The exact-functor map on `Ext` is the actual functor on degree-zero morphisms. -/
theorem mapExactFunctor_mk₀ {X Y : C} (a : X ⟶ Y) :
    (mk₀ a : Ext.{w} X Y 0).mapExactFunctor F =
      (mk₀ (F.map a) : Ext.{w'} (F.obj X) (F.obj Y) 0) := by
  unfold mapExactFunctor mk₀
  rw [LocalizerMorphism.smallShiftedHomMap_mk₀]
  congr 1
  exact NatIso.naturality_2 (F.mapCochainComplexSingleFunctor 0).symm a

/-- Exact-functor maps preserve the actual Yoneda composition of `Ext` classes. -/
theorem mapExactFunctor_comp {X Y Z : C} {a b c : ℕ}
    (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a + b = c) :
    (α.comp β h).mapExactFunctor F =
      (α.mapExactFunctor F).comp (β.mapExactFunctor F) h := by
  letI := (‹HasExt.{w} C› Y Z)
  letI := (‹HasExt.{w} C› X Z)
  letI := (‹HasExt.{w} C› Z Z)
  letI := (‹HasExt.{w'} D› (F.obj Y) (F.obj Z))
  letI := (‹HasExt.{w'} D› (F.obj X) (F.obj Z))
  letI := (‹HasExt.{w'} D› (F.obj Z) (F.obj Z))
  unfold mapExactFunctor comp
  exact (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).smallShiftedHomMap_comp
      ((F.mapCochainComplexSingleFunctor 0).app X)
      ((F.mapCochainComplexSingleFunctor 0).app Y)
      ((F.mapCochainComplexSingleFunctor 0).app Z) α β (by omega)

end CategoryTheory.Abelian.Ext

namespace ArithCoh.SheafCoh

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The inverse representing isomorphism realizes the section-defined equivalence. -/
theorem continuousPullbackFreeYonedaIso_inv_comp (U : Opens Y)
    (H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (a : (continuousSheafPullback f).obj
      (freeYoneda (Opens.grothendieckTopology Y) U) ⟶ H) :
    (continuousPullbackFreeYonedaIso f U).inv ≫ a =
      continuousPullbackFreeYonedaHomEquiv f U H a := by
  simpa only [continuousPullbackFreeYonedaIso, Category.id_comp] using
    (continuousPullbackFreeYonedaHomEquiv_natural f U (𝟙 _) a).symm

/-- Pulling back a free-generator morphism and applying the adjoint evaluation
has the literal section prescribed by the original sheaf morphism. -/
theorem continuousPullbackFreeYonedaIso_sections (U : Opens Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (φ : F ⟶ (continuousSheafPushforward f).obj G)
    (a : freeYoneda (Opens.grothendieckTopology Y) U ⟶ F) :
    homEquivSections ((Opens.map f).obj U) G
      ((continuousPullbackFreeYonedaIso f U).inv ≫
        (continuousSheafPullback f).map a ≫
          ((continuousSheafAdjunction f).homEquiv F G).symm φ) =
      φ.val.app (op U) (homEquivSections U F a) := by
  rw [continuousPullbackFreeYonedaIso_inv_comp,
    continuousPullbackFreeYonedaHomEquiv_sections,
    (continuousSheafAdjunction f).homEquiv_naturality_left,
    Equiv.apply_symm_apply, homEquivSections_postcomp]

variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

/-- The genuine continuous pullback cohomology map computes as the specified
sheaf evaluation on sections in degree zero. -/
theorem continuousSheafCohomologyMap_degree_zero
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (φ : F ⟶ (continuousSheafPushforward f).obj G) (U : Opens Y)
    (x : F.H' 0 U) :
    H0AddEquiv G ((Opens.map f).obj U)
      (continuousSheafCohomologyMap f F G φ 0 U x) =
        φ.val.app (op U) (H0AddEquiv F U x) := by
  obtain ⟨a, rfl⟩ := Ext.homEquiv₀.symm.surjective x
  change H0AddEquiv G ((Opens.map f).obj U)
    (((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      ((Ext.mk₀ a).mapExactFunctor (continuousSheafPullback f)) (zero_add 0)).comp
        (Ext.mk₀ (((continuousSheafAdjunction f).homEquiv F G).symm φ))
          (add_zero 0)) = φ.val.app (op U) (H0AddEquiv F U (Ext.mk₀ a))
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    H0AddEquiv_mk₀, H0AddEquiv_mk₀]
  simpa only [homEquivSections_apply, Category.assoc] using
    continuousPullbackFreeYonedaIso_sections f U F G φ a

end ArithCoh.SheafCoh
