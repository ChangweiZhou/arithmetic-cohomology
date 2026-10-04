module

public import RequestProject.SerreLambda.ExtAtlasComparisonIdentity
public import RequestProject.SerreLambda.ExtConormalSourceRestriction

/-! Actual local Ext sheaf restrictions on the regular-immersion atlas and
its common affine refinements. Equation changes act on one genuine Ext
module, and the restriction maps are the checked exact-functor maps. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The actual common-open Ext comparison, using the restriction of the
original equations of the selected atlas chart. -/
def atlasExtConormalOn (j : A.ι) {V : Y.Opens} (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (idealTopExtModule (RingHom.ker (i.app V).hom) c) ≅
    tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (idealDualConormalModule (RingHom.ker (i.app V).hom) c) :=
  equationExtConormalTildeIsoAtIdeal (atlasEquationFamilyOn A j h)
    (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn_ideal A j hV h)

/-- The two actual Ext comparisons agree on a common affine refinement;
the equality is proved from the actual matrix/Yoneda equation-change law. -/
theorem atlasExtConormalOn_independent (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    atlasExtConormalOn A j hV hj = atlasExtConormalOn A k hV hk :=
  equationExtConormalTildeIsoAtIdeal_independent
    (atlasEquationFamilyOn A j hj) (atlasEquationFamilyOn A k hk)
    (atlasEquationFamilyOn_regular A j hV hj) (atlasEquationFamilyOn_regular A k hV hk)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A j hV hj)
    (atlasEquationFamilyOn_ideal A k hV hk)

/-- The actual Ext restriction from an atlas chart to a smaller ambient
affine open, over the original geometric quotient ring restriction. -/
def atlasExtTildeRestriction (j : A.ι) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).obj (tilde (atlasChartTopExt A j)) ⟶
      tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
        (idealTopExtModule (RingHom.ker (i.app V).hom) c) :=
  equationExtTildeRestrictionAtIdeal (Y.presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat (A.affine j) hV h) (atlasEquationFamily A j)
    (A.ideal j) (RingHom.ker (i.app V).hom) (atlasEquationFamily_ideal A j)
    (atlasEquationFamilyOn_ideal A j hV h)

/-- The actual dual conormal restriction from the same equations, whose
coefficient map has already been certified on every conormal wedge. -/
def atlasDualConormalTildeRestriction (j : A.ι) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).obj (tilde (A.normalDetModule j)) ⟶
      tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
        (idealDualConormalModule (RingHom.ker (i.app V).hom) c) :=
  equationDualConormalRestrictionAtIdeal (Y.presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat (A.affine j) hV h) (atlasEquationFamily A j)
    (atlasEquationFamily_regular A j) (A.ideal j) (RingHom.ker (i.app V).hom)
    (atlasEquationFamily_ideal A j) (atlasEquationFamilyOn_ideal A j hV h)

/-- The existing actual atlas Ext/conormal comparison respects the actual
Ext restriction on every common affine refinement. -/
theorem atlasChartExtConormalIso_restriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).map
        ((tilde.functor (A.quotientRing j)).map (atlasChartExtConormalIso A j).hom) ≫
      atlasDualConormalTildeRestriction A j hV h =
    atlasExtTildeRestriction A j hV h ≫ (atlasExtConormalOn A j hV h).hom := by
  rw [atlasChartExtConormalIso_eq_fixed]
  exact equationExtConormalTildeIsoAtIdeal_restriction
    (Y.presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat (A.affine j) hV h) (atlasEquationFamily A j)
    (atlasEquationFamily_regular A j) (A.ideal j) (RingHom.ker (i.app V).hom)
    (atlasEquationFamily_ideal A j) (atlasEquationFamilyOn_ideal A j hV h)

end ArithCoh.SerreLambda
