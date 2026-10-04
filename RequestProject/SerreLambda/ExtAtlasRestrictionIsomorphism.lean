module

public import RequestProject.SerreLambda.ExtAtlasSourceRestrictionCore
public import RequestProject.SerreLambda.ExtSheafRestrictionIsomorphism

/-! The actual Ext restrictions used by the atlas are isomorphisms after
pullback. This uses their proved tensor inverses, not a redefinition by frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {B S : Type} [CommRing B] [CommRing S] {n : ℕ}

theorem equationExtTildeRestrictionAtIdeal_isIso (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin n → B) (hf : RegularEquationFamily n f) (I : Ideal B) (J : Ideal S)
    (hfI : familyIdeal f = I) (hfJ : familyIdeal (ρ ∘ f) = J) :
    IsIso (equationExtTildeRestrictionAtIdeal ρ hρ f I J hfI hfJ) := by
  subst I; subst J
  exact equationExtTildeRestriction_isIso ρ hρ f hf

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

theorem atlasExtTildeRestriction_isIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    IsIso (atlasExtTildeRestriction A j hV h) :=
  equationExtTildeRestrictionAtIdeal_isIso (Y.presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat (A.affine j) hV h) (atlasEquationFamily A j)
    (atlasEquationFamily_regular A j) (A.ideal j) (RingHom.ker (i.app V).hom)
    (atlasEquationFamily_ideal A j) (atlasEquationFamilyOn_ideal A j hV h)

/-- The original source-open Ext restriction is genuinely invertible. -/
theorem atlasExtSourceRestriction_isIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    IsIso (atlasExtSourceRestriction A j hV h) := by
  letI := atlasExtTildeRestriction_isIso A j hV h
  unfold atlasExtSourceRestriction actualSourceSquareMap
  infer_instance

/-- The actual source-open restriction map with its proved inverse. -/
def atlasExtSourceRestrictionIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).obj
      (atlasChartExtSheaf A j) ≅ atlasRefinedExtSheaf A V hV := by
  letI := atlasExtSourceRestriction_isIso A j hV h
  exact asIso (atlasExtSourceRestriction A j hV h)

end ArithCoh.SerreLambda
