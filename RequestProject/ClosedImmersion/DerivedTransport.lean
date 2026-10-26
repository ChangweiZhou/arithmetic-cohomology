module

public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.ClosedImmersion.DerivedAdjunction
public import RequestProject.ClosedImmersion.PushforwardSectionsCore
public import RequestProject.SheafCohomology.H0SectionsCore

/-! All-degree transport for Mathlib's actual Ext-based sheaf cohomology along
closed embeddings. Exactness and genuine injective preservation are supplied by
`ExactPushforward`; the comparison localizes the actual inverse/direct-image adjunction. -/

@[expose] public section
noncomputable section
universe u

set_option synthInstance.maxHeartbeats 5000
set_option maxErrors 10

namespace ArithCoh.ClosedImmersion
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

local instance derivedTransportInst1 (Z : Type u) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{u})

local instance derivedTransportInst2 (Z : Type u) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance derivedTransportInst3 (X : TopCat.{u}) : Abelian (X.Sheaf AddCommGrpCat.{u}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology X)
    (D := AddCommGrpCat.{u})

local instance derivedTransportInst4 (Z : TopCat.{u}) : HasExt.{u} (Z.Sheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Z)
    AddCommGrpCat.{u}))

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The injective terms stay acyclic for actual sheaf cohomology in every positive degree. -/
theorem pushforwardAb_injective_acyclic
    [CategoryTheory.HasExt.{u} (Y.Sheaf AddCommGrpCat.{u})]
    (I : X.Sheaf AddCommGrpCat.{u}) [Injective I] (q : ℕ) (U : Opens Y) :
    Subsingleton (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj I).H' (q + 1) U) := by
  haveI := pushforwardAb_preservesInjectiveObjects f
  exact CategoryTheory.Abelian.Ext.subsingleton_of_injective _ _ q

/-- The section functor on an open, with values forgotten to types. -/
def sectionsTypeFunctor (U : Opens X) : X.Sheaf AddCommGrpCat.{u} ⥤ Type u :=
  CategoryTheory.sheafToPresheaf _ _ ⋙
    (evaluation _ _).obj (op U) ⋙ forget AddCommGrpCat.{u}

/-- The project's `freeYoneda` represents the actual section functor. -/
def sectionsCorepresentable (U : Opens X) :
    (sectionsTypeFunctor U).CorepresentableBy
      (ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology X) U) where
  homEquiv {Y} := ArithCoh.SheafCoh.homEquivSections
    (J := Opens.grothendieckTopology X) U Y
  homEquiv_comp {Y Y'} φ ψ := by
    change ArithCoh.SheafCoh.homEquivSections U Y' (ψ ≫ φ) =
      φ.val.app (op U) (ArithCoh.SheafCoh.homEquivSections U Y ψ)
    rfl

/-- Inverse image carries the free abelian sheaf of an open to the corresponding
free abelian sheaf of its inverse image, by its genuine section-representing property. -/
def pullbackFreeYonedaIso (U : Opens Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
      (ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology Y) U) ≅
        ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology X) ((Opens.map f).obj U) := by
  let e : (sectionsTypeFunctor ((Opens.map f).obj U)).CorepresentableBy
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj
        (ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology Y) U)) :=
    { homEquiv := fun {G} =>
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).homEquiv
          (ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology Y) U) G).trans
            (ArithCoh.SheafCoh.homEquivSections (J := Opens.grothendieckTopology Y) U
              ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj G))
      homEquiv_comp := by
        intro F G φ ψ
        dsimp only [Equiv.trans_apply]
        rw [Adjunction.homEquiv_naturality_right]
        rfl }
  exact e.uniqueUpToIso (sectionsCorepresentable ((Opens.map f).obj U))


/-- All-degree transport for Mathlib's actual derived-functor cohomology along
an actual closed embedding. The proof localizes the exact inverse/direct-image
adjunction, and identifies inverse image of the section-representing free sheaf. -/
def closedEmbedding_sheafH'_equiv (hf : IsClosedEmbedding f)
    [HasExt.{u} (X.Sheaf AddCommGrpCat.{u})]
    [HasExt.{u} (Y.Sheaf AddCommGrpCat.{u})]
    (F : X.Sheaf AddCommGrpCat.{u}) (q : ℕ) (U : Opens Y) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F).H' q U ≃+
      F.H' q ((Opens.map f).obj U) := by
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  haveI : PreservesFiniteLimits L := pullbackAb_preservesFiniteLimits f
  haveI : L.Additive := Functor.additive_of_preserves_binary_products _
  haveI : R.Additive := Functor.additive_of_preserves_binary_products _
  haveI : PreservesFiniteColimits R := pushforwardAb_preservesFiniteColimits f hf
  letI := HasDerivedCategory.standard (X.Sheaf AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard (Y.Sheaf AddCommGrpCat.{u})
  exact (exactAdjunctionExtAddEquiv
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)
    (ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology Y) U) F q).symm.trans
      (((Abelian.extFunctor q).mapIso (pullbackFreeYonedaIso f U).symm.op).app F).addCommGroupIsoToAddEquiv

/-- Coefficient naturality of closed-embedding transport for Mathlib's actual sheaf
cohomology maps. This is the square used to transport a geometric base-ring action. -/
theorem closedEmbedding_sheafH'_equiv_naturality (hf : IsClosedEmbedding f)
    [HasExt.{u} (X.Sheaf AddCommGrpCat.{u})]
    [HasExt.{u} (Y.Sheaf AddCommGrpCat.{u})]
    {F G : X.Sheaf AddCommGrpCat.{u}} (φ : F ⟶ G) (q : ℕ) (U : Opens Y)
    (x : ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F).H' q U) :
    closedEmbedding_sheafH'_equiv f hf G q U
        (((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ q).map
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map φ)).app (op U) x) =
      ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ q).map φ).app
        (op ((Opens.map f).obj U)) (closedEmbedding_sheafH'_equiv f hf F q U x) := by
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} f
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f
  haveI : PreservesFiniteLimits L := pullbackAb_preservesFiniteLimits f
  haveI : L.Additive := Functor.additive_of_preserves_binary_products _
  haveI : R.Additive := Functor.additive_of_preserves_binary_products _
  haveI : PreservesFiniteColimits R := pushforwardAb_preservesFiniteColimits f hf
  letI := HasDerivedCategory.standard (X.Sheaf AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard (Y.Sheaf AddCommGrpCat.{u})
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f
  let A := ArithCoh.SheafCoh.freeYoneda (Opens.grothendieckTopology Y) U
  let e := pullbackFreeYonedaIso f U
  change (Abelian.Ext.mk₀ e.inv).comp
      ((exactAdjunctionExtAddEquiv adj A G q).symm
        (x.comp (Abelian.Ext.mk₀ (R.map φ)) (add_zero q))) (zero_add q) =
    ((Abelian.Ext.mk₀ e.inv).comp
      ((exactAdjunctionExtAddEquiv adj A F q).symm x) (zero_add q)).comp
        (Abelian.Ext.mk₀ φ) (add_zero q)
  rw [exactAdjunctionExtAddEquiv_symm_naturality_right]
  exact (Abelian.Ext.comp_assoc _ _ _ _ _ (by omega)).symm

section SchemeTransport

open AlgebraicGeometry ArithCoh.Curves ArithCoh.SheafCoh

variable {S T : Scheme.{u}} (i : S ⟶ T) [IsClosedImmersion i]
    (M : S.Modules) (q : ℕ)

/-- CI4 for the actual underlying abelian sheaf of the actual module direct image. -/
def closedImmersion_sheafH_equiv :
    (modAb (pushforward i M)).H' q ⊤ ≃+ (modAb M).H' q ⊤ :=
  closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (modAb M) q ⊤

variable {R : Type u} [CommRing R]

/-- CI4/CI8: the all-degree equivalence is linear for the canonical structure-ring
endomorphism actions, using the same existing `HR` objects on both sides. -/
def closedImmersion_sheafH_linearEquiv (φ : R →+* Γ(T, ⊤)) :
    HR φ (pushforward i M) q ≃ₗ[R] HR (i.appTop.hom.comp φ) M q where
  toAddEquiv := closedImmersion_sheafH_equiv i M q
  map_smul' r x := by
    change closedImmersion_sheafH_equiv i M q
      (H'map (baseAct φ (pushforward i M) r) q ⊤ x) =
        H'map (baseAct (i.appTop.hom.comp φ) M r) q ⊤
          (closedImmersion_sheafH_equiv i M q x)
    rw [baseAct_pushforward]
    exact closedEmbedding_sheafH'_equiv_naturality i.base i.isClosedEmbedding
      (baseAct (i.appTop.hom.comp φ) M r) q ⊤ x

/-- The scalar square for a morphism over the specified affine base. -/
def closedImmersion_sheafH_overBase_linearEquiv
    (pY : T ⟶ Spec (CommRingCat.of R)) :
    HR (baseHom pY) (pushforward i M) q ≃ₗ[R] HR (baseHom (i ≫ pY)) M q := by
  simpa only [baseHom_comp] using
    closedImmersion_sheafH_linearEquiv i M q (baseHom pY)

/-- Named form of the scalar commuting square, for the canonical base actions in every degree. -/
theorem closedImmersion_sheafH_smul (φ : R →+* Γ(T, ⊤)) (r : R)
    (x : HR φ (pushforward i M) q) :
    closedImmersion_sheafH_linearEquiv i M q φ (r • x) =
      r • closedImmersion_sheafH_linearEquiv i M q φ x :=
  (closedImmersion_sheafH_linearEquiv i M q φ).map_smul r x

/-- Arithmetic-base transport for a closed immersion commuting with specified structure maps. -/
def closedImmersion_sheafH_over_linearEquiv
    (pS : S ⟶ Spec (CommRingCat.of R)) (pT : T ⟶ Spec (CommRingCat.of R))
    (hi : i ≫ pT = pS) :
    HR (baseHom pT) (pushforward i M) q ≃ₗ[R] HR (baseHom pS) M q := by
  subst pS
  exact closedImmersion_sheafH_overBase_linearEquiv i M q pT

end SchemeTransport

end ArithCoh.ClosedImmersion
