module

public import RequestProject.SerreLambda.ExtAtlasSourceRestrictionComponents

/-! The original atlas Ext comparison on actual source affine refinements. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The existing atlas Ext/normal-determinant sheaf comparison commutes with
its genuine restriction on every source affine refinement. -/
theorem atlasChartExtNormalDetSheafIso_restriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).map
        (atlasChartExtNormalDetSheafIso A j).hom ≫
      atlasDualConormalSourceRestriction A j hV h =
    atlasExtSourceRestriction A j hV h ≫ (atlasRefinedExtConormalIso A j hV h).hom := by
  have actualResult := actualSourceSquareMap_with_components
    (X.homOfLE (i.preimage_mono h))
    (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
    (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
    (affineSourceChartMap_restriction i (A.affine j) hV h)
    ((tilde.functor (A.quotientRing j)).map (atlasChartExtConormalIso A j).hom)
    (atlasExtConormalOn A j hV h).hom
    (atlasExtTildeRestriction A j hV h) (atlasDualConormalTildeRestriction A j hV h)
    (atlasChartExtNormalDetSheafIso A j).hom
    (atlasRefinedExtConormalIso A j hV h).hom
    (atlasExtSourceRestriction A j hV h) (atlasDualConormalSourceRestriction A j hV h)
    (atlasChartExtNormalDetSheafIso_hom A j) (atlasRefinedExtConormalIso_hom A j hV h)
    (atlasExtSourceRestriction_eq A j hV h) (atlasDualConormalSourceRestriction_eq A j hV h)
    (atlasChartExtConormalIso_restriction A j hV h)
  exact actualResult

end ArithCoh.SerreLambda
