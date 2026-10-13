module

public import RequestProject.ClosedImmersion.ClosedEmbeddingCohomologyCore

public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.ClosedImmersion.DerivedAdjunction
public import RequestProject.ClosedImmersion.PushforwardSections
public import RequestProject.SheafCohomology.H0Sections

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

local instance (Z : Type u) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{u})

local instance (Z : Type u) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : TopCat.{u}) : Abelian (X.Sheaf AddCommGrpCat.{u}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology X)
    (D := AddCommGrpCat.{u})

local instance (Z : TopCat.{u}) : HasExt.{u} (Z.Sheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Z)
    AddCommGrpCat.{u}))

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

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
