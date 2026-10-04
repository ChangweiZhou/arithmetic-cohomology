module

public import RequestProject.SerreLambda.ExtAtlasSourceRestrictionCore

/-! Opaque component identities for the original atlas comparison and actual
source restriction maps. They prevent conversion from unfolding the complete
concrete sheaf maps inside a large square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Square
variable {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (h : f ≫ g = a ≫ k)
    {M M' : S.Modules} {N N' : R.Modules}

theorem actualSourceSquareMap_with_components
    (u : M ⟶ M') (v : N ⟶ N')
    (d : (Scheme.Modules.pullback k).obj M ⟶ N)
    (d' : (Scheme.Modules.pullback k).obj M' ⟶ N')
    (e : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj M')
    (q : (Scheme.Modules.pullback a).obj N ⟶ (Scheme.Modules.pullback a).obj N')
    (δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶
      (Scheme.Modules.pullback a).obj N)
    (δ' : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M') ⟶
      (Scheme.Modules.pullback a).obj N')
    (he : e = (Scheme.Modules.pullback g).map u)
    (hq : q = (Scheme.Modules.pullback a).map v)
    (hδ : δ = actualSourceSquareMap f g a k h d)
    (hδ' : δ' = actualSourceSquareMap f g a k h d')
    (hd : (Scheme.Modules.pullback k).map u ≫ d' = d ≫ v) :
    (Scheme.Modules.pullback f).map e ≫ δ' = δ ≫ q := by
  rw [he, hq, hδ, hδ']
  exact actualSourceSquareMap_naturality f g a k h u v d d' hd
end Square

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

theorem atlasChartExtNormalDetSheafIso_hom (j : A.ι) :
    (atlasChartExtNormalDetSheafIso A j).hom =
      (Scheme.Modules.pullback (affineSourceChartMap i (A.U j) (A.affine j))).map
        ((tilde.functor (A.quotientRing j)).map (atlasChartExtConormalIso A j).hom) := rfl

theorem atlasRefinedExtConormalIso_hom (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (atlasRefinedExtConormalIso A j hV h).hom =
      (Scheme.Modules.pullback (affineSourceChartMap i V hV)).map
        (atlasExtConormalOn A j hV h).hom := rfl

theorem atlasExtSourceRestriction_eq (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasExtSourceRestriction A j hV h =
      actualSourceSquareMap (X.homOfLE (i.preimage_mono h))
        (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
        (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
        (affineSourceChartMap_restriction i (A.affine j) hV h)
        (atlasExtTildeRestriction A j hV h) := rfl

theorem atlasDualConormalSourceRestriction_eq (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasDualConormalSourceRestriction A j hV h =
      actualSourceSquareMap (X.homOfLE (i.preimage_mono h))
        (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
        (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
        (affineSourceChartMap_restriction i (A.affine j) hV h)
        (atlasDualConormalTildeRestriction A j hV h) := rfl

end ArithCoh.SerreLambda
