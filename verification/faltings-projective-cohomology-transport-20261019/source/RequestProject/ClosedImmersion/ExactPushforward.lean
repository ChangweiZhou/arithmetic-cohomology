module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual closed-embedding direct image is exact, and its abelian-sheaf version
preserves injectives in the category used by Mathlib's sheaf cohomology. -/

@[expose] public section
noncomputable section
universe u w

set_option synthInstance.maxHeartbeats 2000
set_option maxErrors 10

namespace ArithCoh.ClosedImmersion
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

local instance (X : TopCat.{u}) : Abelian (X.Sheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (Abelian (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}))

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The actual topological inverse image of abelian sheaves is left exact. -/
theorem pullbackAb_preservesFiniteLimits :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  exact Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
    (Opens.map f) AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- Direct image of abelian sheaves preserves injectives, by the genuine inverse-image
adjunction and the left exactness of inverse image. This holds for every continuous map. -/
theorem pushforwardAb_preservesInjectiveObjects :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesInjectiveObjects := by
  haveI := pullbackAb_preservesFiniteLimits f
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)

/-- Direct image along a closed embedding preserves local surjectivity. On the image,
use the induced topology to lift a source neighborhood; off the image, use its open
complement, on whose inverse image every section is zero. -/
theorem pushforwardAb_isLocallySurjective (hf : IsClosedEmbedding f)
    {F G : X.Sheaf AddCommGrpCat.{u}} (φ : F ⟶ G) [CategoryTheory.Sheaf.IsLocallySurjective φ] :
    CategoryTheory.Sheaf.IsLocallySurjective
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map φ) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U t y hy
  classical
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨V, i, ⟨s, hs⟩, hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff φ.val).1
        (inferInstance : CategoryTheory.Sheaf.IsLocallySurjective φ)
        ((Opens.map f).obj U) t x hy
    obtain ⟨W, hW, eW⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
    let B : Opens Y := U ⊓ ⟨W, hW⟩
    have hBV : (Opens.map f).obj B ≤ V := by
      intro z hz
      change f z ∈ (U : Set Y) ∩ W at hz
      change z ∈ (V : Set X)
      rw [← eW]
      exact hz.2
    change φ.val.app _ s = G.val.map i.op t at hs
    refine ⟨B, homOfLE inf_le_left, ⟨F.val.map (homOfLE hBV).op s, ?_⟩, ?_⟩
    · change φ.val.app _ (F.val.map (homOfLE hBV).op s) =
        G.val.map ((Opens.map f).map (homOfLE inf_le_left : B ⟶ U)).op t
      rw [← ConcreteCategory.comp_apply, φ.val.naturality, ConcreteCategory.comp_apply, hs]
      rw [← ConcreteCategory.comp_apply, ← G.val.map_comp]
      rfl
    · exact ⟨hy, by change x ∈ f ⁻¹' W; rw [eW]; exact hx⟩
  · let B : Opens Y := U ⊓ ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
    have hB : (Opens.map f).obj B = ⊥ := by
      ext x
      change (f x ∈ U ∧ f x ∉ Set.range f) ↔ False
      exact ⟨fun hx => hx.2 ⟨x, rfl⟩, False.elim⟩
    haveI : Subsingleton (G.val.obj (op ((Opens.map f).obj B))) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp (G.isTerminalOfEqEmpty hB).isZero
    refine ⟨B, homOfLE inf_le_left, ⟨0, ?_⟩, ⟨hy, h⟩⟩
    change φ.val.app (op ((Opens.map f).obj B)) 0 = _
    exact Subsingleton.elim _ _

/-- A closed embedding's abelian-sheaf direct image preserves epimorphisms. -/
theorem pushforwardAb_preservesEpimorphisms (hf : IsClosedEmbedding f) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesEpimorphisms where
  preserves {F G} φ hφ := by
    haveI := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).2 hφ
    exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map φ)).1
        (pushforwardAb_isLocallySurjective f hf φ)

/-- Genuine exactness of direct image for a closed embedding, obtained from preserved
kernels and the proved local lifting of epimorphisms. -/
theorem pushforwardAb_preservesHomology (hf : IsClosedEmbedding f) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).PreservesHomology := by
  haveI := pushforwardAb_preservesEpimorphisms f hf
  haveI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Right exactness needed by Mathlib's exact-functor map on its actual Ext groups. -/
theorem pushforwardAb_preservesFiniteColimits (hf : IsClosedEmbedding f) :
    PreservesFiniteColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) := by
  haveI := pushforwardAb_preservesHomology f hf
  haveI : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.preservesFiniteColimits_of_preservesHomology _


section ModuleExactness

open AlgebraicGeometry

/-- Forgetting module structures from sheaves preserves finite colimits. The proof uses
the actual presheaf colimits and actual module sheafification, not an assumed exactness. -/
theorem modulesToAb_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) := by
  haveI : HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    HasSheafify.isRightAdjoint
  let R := X.ringCatSheaf
  let L := PresheafOfModules.sheafification.{u} (𝟙 R.val)
  let I := SheafOfModules.forget.{u} R
  let U := SheafOfModules.toSheaf.{u} R
  let adj : L ⊣ I := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.val)
  haveI : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  haveI : PreservesFiniteColimits (L ⋙ U) := by
    change PreservesFiniteColimits
      (PresheafOfModules.toPresheaf R.val ⋙ presheafToSheaf _ AddCommGrpCat.{u})
    infer_instance
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  haveI : PreservesColimit ((K ⋙ I) ⋙ L) U :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (K ⋙ I)))
      (isColimitOfPreserves (L ⋙ U) (colimit.isColimit (K ⋙ I)))
  exact preservesColimit_of_iso_diagram U
    (Functor.associator K I L ≪≫
      Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫
      K.rightUnitor)

/-- CI2 in the required category: actual closed-immersion pushforward of module sheaves
preserves epimorphisms by the proved exact forgetful and abelian-sheaf direct-image functors. -/
theorem closedImmersion_pushforward_preservesEpimorphisms
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    (Scheme.Modules.pushforward i).PreservesEpimorphisms where
  preserves {M N} φ hφ := by
    haveI := modulesToAb_preservesFiniteColimits X
    haveI := pushforwardAb_preservesEpimorphisms i.base i.isClosedEmbedding
    apply (SheafOfModules.toSheaf.{u} Y.ringCatSheaf).epi_of_epi_map
    change Epi ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).map
      ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ))
    infer_instance

/-- CI2: genuine exactness of the actual scheme module-sheaf pushforward for a closed immersion. -/
theorem closedImmersion_pushforward_preservesHomology
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    (Scheme.Modules.pushforward i).PreservesHomology := by
  haveI := closedImmersion_pushforward_preservesEpimorphisms i
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The actual closed-immersion module direct image is also right exact. -/
theorem closedImmersion_pushforward_preservesFiniteColimits
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    PreservesFiniteColimits (Scheme.Modules.pushforward i) := by
  haveI := closedImmersion_pushforward_preservesHomology i
  exact Functor.preservesFiniteColimits_of_preservesHomology _

/-- Explicit short-exact-sequence form of CI2 in the scheme module-sheaf category. -/
theorem closedImmersion_pushforward_shortExact
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (Scheme.Modules.pushforward i)).ShortExact := by
  haveI := closedImmersion_pushforward_preservesFiniteColimits i
  exact hS.map_of_exact _

end ModuleExactness

end ArithCoh.ClosedImmersion
