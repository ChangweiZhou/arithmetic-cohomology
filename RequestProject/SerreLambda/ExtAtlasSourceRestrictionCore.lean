module

public import RequestProject.SerreLambda.ExtAtlasExtRestriction
public import RequestProject.SerreLambda.ExtGlobalChartRestrictionMap

/-! The genuine coefficient restrictions on the actual source chart sheaves.
All source-open transports use the existing canonical pullback comparison. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

/-- The original affine chart maps respect actual open inclusions. -/
theorem affineOpen_isoSpec_restriction {Z : Scheme.{0}} {U V : Z.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    Z.homOfLE h ≫ hU.isoSpec.hom =
      hV.isoSpec.hom ≫ Spec.map (Z.presheaf.map (homOfLE h).op) := by
  apply (cancel_mono hU.fromSpec).mp
  rw [Category.assoc, Category.assoc, hU.map_fromSpec hV (homOfLE h).op]
  simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]

/-- The actual quotient/source chart map, on the original source open. -/
def affineSourceChartMap {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (i ⁻¹ᵁ U).toScheme ⟶ Spec (CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)) :=
  (hU.preimage i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom)

theorem affineSourceChartMap_restriction {X Y : Scheme.{0}} (i : X ⟶ Y)
    [IsClosedImmersion i] {U V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) :
    X.homOfLE (i.preimage_mono h) ≫ affineSourceChartMap i U hU =
      affineSourceChartMap i V hV ≫
        Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)) := by
  unfold affineSourceChartMap
  rw [← Category.assoc, affineOpen_isoSpec_restriction, Category.assoc,
    conormalSourceSpec_square i h hU hV, ← Category.assoc]

section Square
variable {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (h : f ≫ g = a ≫ k)

/-- The canonical comparison of the two actual iterated pullbacks. -/
def actualSourceSquareIso :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback k ⋙ Scheme.Modules.pullback a :=
  Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp a k).symm

/-- Apply an independently specified coefficient sheaf map through that square. -/
def actualSourceSquareMap {M : S.Modules} {N : R.Modules}
    (d : (Scheme.Modules.pullback k).obj M ⟶ N) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶
      (Scheme.Modules.pullback a).obj N :=
  (actualSourceSquareIso f g a k h).hom.app M ≫ (Scheme.Modules.pullback a).map d

/-- A genuine coefficient square is preserved under canonical source transport. -/
theorem actualSourceSquareMap_naturality {M M' : S.Modules} {N N' : R.Modules}
    (u : M ⟶ M') (v : N ⟶ N')
    (d : (Scheme.Modules.pullback k).obj M ⟶ N)
    (d' : (Scheme.Modules.pullback k).obj M' ⟶ N')
    (hd : (Scheme.Modules.pullback k).map u ≫ d' = d ≫ v) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map u) ≫
        actualSourceSquareMap f g a k h d' =
      actualSourceSquareMap f g a k h d ≫ (Scheme.Modules.pullback a).map v := by
  have hn := (actualSourceSquareIso f g a k h).hom.naturality u
  change (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map u) ≫
      (actualSourceSquareIso f g a k h).hom.app M' =
    (actualSourceSquareIso f g a k h).hom.app M ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback k).map u) at hn
  unfold actualSourceSquareMap
  rw [← Category.assoc, hn, Category.assoc, ← Functor.map_comp, hd,
    Functor.map_comp, ← Category.assoc]

end Square

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- Genuine top Ext on the actual smaller source affine open. -/
def atlasRefinedExtSheaf (A : RegularImmersionAtlas i c) (V : Y.Opens) (hV : IsAffineOpen V) :
    (i ⁻¹ᵁ V).toScheme.Modules :=
  (Scheme.Modules.pullback (affineSourceChartMap i V hV)).obj
    (tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (idealTopExtModule (RingHom.ker (i.app V).hom) c))

def atlasRefinedDualConormalSheaf (A : RegularImmersionAtlas i c) (V : Y.Opens) (hV : IsAffineOpen V) :
    (i ⁻¹ᵁ V).toScheme.Modules :=
  (Scheme.Modules.pullback (affineSourceChartMap i V hV)).obj
    (tilde (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (idealDualConormalModule (RingHom.ker (i.app V).hom) c))

def atlasRefinedExtConormalIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasRefinedExtSheaf A V hV ≅ atlasRefinedDualConormalSheaf A V hV :=
  (Scheme.Modules.pullback (affineSourceChartMap i V hV)).mapIso
    (atlasExtConormalOn A j hV h)

theorem atlasRefinedExtConormalIso_independent (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    atlasRefinedExtConormalIso A j hV hj = atlasRefinedExtConormalIso A k hV hk := by
  unfold atlasRefinedExtConormalIso
  rw [atlasExtConormalOn_independent A j k hV hj hk]

/-- Actual Ext restriction to the source refinement, from the original atlas sheaf. -/
def atlasExtSourceRestriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).obj
      (atlasChartExtSheaf A j) ⟶ atlasRefinedExtSheaf A V hV :=
  actualSourceSquareMap (X.homOfLE (i.preimage_mono h))
    (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
    (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
    (affineSourceChartMap_restriction i (A.affine j) hV h)
    (atlasExtTildeRestriction A j hV h)

/-- Independently constructed dual conormal restriction on the same source opens. -/
def atlasDualConormalSourceRestriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).obj
      (A.normalDetSheaf j) ⟶ atlasRefinedDualConormalSheaf A V hV :=
  actualSourceSquareMap (X.homOfLE (i.preimage_mono h))
    (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
    (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
    (affineSourceChartMap_restriction i (A.affine j) hV h)
    (atlasDualConormalTildeRestriction A j hV h)

end ArithCoh.SerreLambda
