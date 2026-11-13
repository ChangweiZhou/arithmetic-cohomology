module

-- Port note (M4/G05 session, 2026-10-31): the only change is three added imports,
--   Mathlib.CategoryTheory.Sites.LeftExact, Mathlib.Algebra.Category.Grp.FilteredColimits,
--   Mathlib.Algebra.Category.Grp.Limits.
-- They supply `HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat` (and hence
-- `IsRightAdjoint` of `sheafPushforwardContinuous`), which the Mathlib 4.28 imports above no
-- longer provide transitively. No statement, definition or proof was changed.

public import RequestProject.SheafCohomology.H0Sections
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Actual continuous inverse image and derived sheaf cohomology

The inverse image along a continuous map is exact. Its adjunction identifies
the inverse image of the free abelian sheaf on an open with the free abelian
sheaf on the actual inverse-image open. This supplies a genuine map on Ext-
defined sheaf cohomology from a specified sheaf evaluation morphism.
No comparison-isomorphism or GAGA hypothesis is used or concluded.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace ArithCoh.SheafCoh

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- Inverse image on the actual small sites of opens, with raw sheaf categories. -/
def continuousSheafPullback :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat :=
  (Opens.map f).sheafPullback AddCommGrpCat _ _

/-- Direct image retains literal sections on inverse-image opens. -/
def continuousSheafPushforward :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat _ _

/-- The actual inverse/direct image adjunction. -/
def continuousSheafAdjunction :
    continuousSheafPullback f ⊣ continuousSheafPushforward f :=
  (Opens.map f).sheafAdjunctionContinuous AddCommGrpCat _ _

instance continuousSheafPullback_leftAdjoint :
    (continuousSheafPullback f).IsLeftAdjoint :=
  (continuousSheafAdjunction f).isLeftAdjoint

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
instance continuousSheafPullback_preservesFiniteLimits :
    PreservesFiniteLimits (continuousSheafPullback f) := by
  unfold continuousSheafPullback
  exact CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits
    (Opens.map f) AddCommGrpCat _ _

instance continuousSheafPullback_additive : (continuousSheafPullback f).Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products _

/-- Evaluation of the actual free-generator section commutes with postcomposition. -/
theorem homEquivSections_postcomp {Z : TopCat.{0}} (U : Opens Z)
    {F G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat}
    (a : freeYoneda (Opens.grothendieckTopology Z) U ⟶ F) (b : F ⟶ G) :
    homEquivSections U G (a ≫ b) = b.val.app (op U) (homEquivSections U F a) := by
  rw [homEquivSections_apply, homEquivSections_apply]
  rfl

/-- Both actual free sheaves represent the same inverse-image section functor. -/
def continuousPullbackFreeYonedaHomEquiv (U : Opens Y)
    (H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat) :
    ((continuousSheafPullback f).obj
      (freeYoneda (Opens.grothendieckTopology Y) U) ⟶ H) ≃
        (freeYoneda (Opens.grothendieckTopology X) ((Opens.map f).obj U) ⟶ H) :=
  ((continuousSheafAdjunction f).homEquiv _ H).trans
    ((homEquivSections U ((continuousSheafPushforward f).obj H)).trans
      (homEquivSections ((Opens.map f).obj U) H).symm)

/-- The representing equivalence sends a morphism to its literal adjoint section. -/
theorem continuousPullbackFreeYonedaHomEquiv_sections (U : Opens Y)
    (H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (a : (continuousSheafPullback f).obj
      (freeYoneda (Opens.grothendieckTopology Y) U) ⟶ H) :
    homEquivSections ((Opens.map f).obj U) H
      (continuousPullbackFreeYonedaHomEquiv f U H a) =
        homEquivSections U ((continuousSheafPushforward f).obj H)
          ((continuousSheafAdjunction f).homEquiv _ H a) :=
  (homEquivSections ((Opens.map f).obj U) H).apply_symm_apply _

/-- The representing equivalence is natural in its actual target sheaf. -/
theorem continuousPullbackFreeYonedaHomEquiv_natural (U : Opens Y)
    {H H' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (a : (continuousSheafPullback f).obj
      (freeYoneda (Opens.grothendieckTopology Y) U) ⟶ H) (b : H ⟶ H') :
    continuousPullbackFreeYonedaHomEquiv f U H' (a ≫ b) =
      continuousPullbackFreeYonedaHomEquiv f U H a ≫ b := by
  apply (homEquivSections ((Opens.map f).obj U) H').injective
  rw [continuousPullbackFreeYonedaHomEquiv_sections, homEquivSections_postcomp,
    continuousPullbackFreeYonedaHomEquiv_sections,
    (continuousSheafAdjunction f).homEquiv_naturality_right,
    homEquivSections_postcomp]
  rfl

/-- Inverse image of the actual free sheaf on U is the free sheaf on f⁻¹(U). -/
def continuousPullbackFreeYonedaIso (U : Opens Y) :
    (continuousSheafPullback f).obj (freeYoneda (Opens.grothendieckTopology Y) U) ≅
      freeYoneda (Opens.grothendieckTopology X) ((Opens.map f).obj U) where
  hom := (continuousPullbackFreeYonedaHomEquiv f U _).symm (𝟙 _)
  inv := continuousPullbackFreeYonedaHomEquiv f U _ (𝟙 _)
  hom_inv_id := by
    apply (continuousPullbackFreeYonedaHomEquiv f U _).injective
    rw [continuousPullbackFreeYonedaHomEquiv_natural, Equiv.apply_symm_apply,
      Category.id_comp]
  inv_hom_id := by
    have h := continuousPullbackFreeYonedaHomEquiv_natural f U (𝟙 _)
      ((continuousPullbackFreeYonedaHomEquiv f U _).symm (𝟙 _))
    simpa only [Category.id_comp, Equiv.apply_symm_apply] using h.symm

variable [HasExt.{0} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

/-- A genuine cross-site cohomology map induced by actual sheaf evaluation.
The construction does not assert that this map is bijective. -/
def continuousSheafCohomologyMap
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (φ : F ⟶ (continuousSheafPushforward f).obj G) (q : ℕ) (U : Opens Y) :
    F.H' q U →+ G.H' q ((Opens.map f).obj U) :=
  ((Ext.mk₀ (((continuousSheafAdjunction f).homEquiv F G).symm φ)).postcomp
    (freeYoneda (Opens.grothendieckTopology X) ((Opens.map f).obj U)) (add_zero q)).comp
      (((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).precomp
        ((continuousSheafPullback f).obj F) (zero_add q)).comp
          ((continuousSheafPullback f).mapExtAddHom
            (freeYoneda (Opens.grothendieckTopology Y) U) F q))

end ArithCoh.SheafCoh
