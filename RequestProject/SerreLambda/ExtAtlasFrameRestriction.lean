module

public import RequestProject.SerreLambda.ExtAtlasSourceRestriction
public import RequestProject.SerreLambda.ExtAtlasRestrictionIsomorphism
public import RequestProject.SerreLambda.ExtConormalFrameGeneratorCore
public import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence
public import RequestProject.SerreLambda.ExtCoefficientFrameRestriction

/-! The original equation-normalized Ext frame on actual source refinements.
All restriction arrows are the independently constructed coefficient maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section SourceFrame
variable {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (h : f ≫ g = a ≫ k)
    {M : S.Modules} {N : R.Modules}

/-- Genuine coefficient-frame compatibility survives the canonical
commuting source square, including its structure-module unit. -/
theorem actualSourceSquareMap_frame
    (u : M ⟶ SheafOfModules.unit S.ringCatSheaf)
    (v : N ⟶ SheafOfModules.unit R.ringCatSheaf)
    (d : (Scheme.Modules.pullback k).obj M ⟶ N)
    (hd : (Scheme.Modules.pullback k).map u ≫ (pullbackUnitIso k).hom = d ≫ v) :
    (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback g).map u ≫ (pullbackUnitIso g).hom) ≫
      (pullbackUnitIso f).hom =
    actualSourceSquareMap f g a k h d ≫
      ((Scheme.Modules.pullback a).map v ≫ (pullbackUnitIso a).hom) := by
  have hn := actualSourceSquareMap_naturality f g a k h u v d
    (pullbackUnitIso k).hom hd
  have hc := actualSourceSquareIso_unit f g a k h
  have he := congrArg (fun t => t ≫ (pullbackUnitIso a).hom) hn
  simpa only [Functor.map_comp, actualSourceSquareMap, Category.assoc, hc] using he

/-- Keep the original concrete frames and restriction arrow opaque while
using their separately recorded canonical component formulas. -/
theorem actualSourceSquareMap_frame_with_components
    (u : M ⟶ SheafOfModules.unit S.ringCatSheaf)
    (v : N ⟶ SheafOfModules.unit R.ringCatSheaf)
    (d : (Scheme.Modules.pullback k).obj M ⟶ N)
    (e : (Scheme.Modules.pullback g).obj M ⟶ SheafOfModules.unit Q.ringCatSheaf)
    (q : (Scheme.Modules.pullback a).obj N ⟶ SheafOfModules.unit P.ringCatSheaf)
    (δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶
      (Scheme.Modules.pullback a).obj N)
    (he : e = (Scheme.Modules.pullback g).map u ≫ (pullbackUnitIso g).hom)
    (hq : q = (Scheme.Modules.pullback a).map v ≫ (pullbackUnitIso a).hom)
    (hδ : δ = actualSourceSquareMap f g a k h d)
    (hd : (Scheme.Modules.pullback k).map u ≫ (pullbackUnitIso k).hom = d ≫ v) :
    (Scheme.Modules.pullback f).map e ≫ (pullbackUnitIso f).hom = δ ≫ q := by
  rw [he, hq, hδ]
  exact actualSourceSquareMap_frame f g a k h u v d hd

/-- Compose two literal restriction squares before specializing their
objects and maps to concrete sheaf constructions. -/
theorem pullbackFrame_comp_restriction
    {E D : Q.Modules} {E' D' : P.Modules}
    (e : E ⟶ D) (e' : E' ⟶ D')
    (r : (Scheme.Modules.pullback f).obj E ⟶ E')
    (d : (Scheme.Modules.pullback f).obj D ⟶ D')
    (v : D ⟶ SheafOfModules.unit Q.ringCatSheaf)
    (v' : D' ⟶ SheafOfModules.unit P.ringCatSheaf)
    (t : E ⟶ SheafOfModules.unit Q.ringCatSheaf)
    (t' : E' ⟶ SheafOfModules.unit P.ringCatSheaf)
    (ht : t = e ≫ v) (ht' : t' = e' ≫ v')
    (he : (Scheme.Modules.pullback f).map e ≫ d = r ≫ e')
    (hv : (Scheme.Modules.pullback f).map v ≫ (pullbackUnitIso f).hom = d ≫ v') :
    (Scheme.Modules.pullback f).map t ≫ (pullbackUnitIso f).hom = r ≫ t' := by
  rw [ht, ht', Functor.map_comp, Category.assoc, hv, ← Category.assoc, he,
    Category.assoc]

end SourceFrame

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The equation determinant frame on the actual refined dual conormal sheaf. -/
def atlasRefinedDualConormalSheafFrame (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasRefinedDualConormalSheaf A V hV ≅
      SheafOfModules.unit (i ⁻¹ᵁ V).toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback (affineSourceChartMap i V hV)).mapIso
    (equationDualConormalTildeFrameAtIdeal (atlasEquationFamilyOn A j h)
      (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
      (atlasEquationFamilyOn_ideal A j hV h)) ≪≫
    pullbackUnitIso (affineSourceChartMap i V hV)

/-- The refined frame uses the actual refined Ext/conormal comparison and
its actual ordered equation determinant; the Ext restriction is not redefined. -/
def atlasRefinedExtSheafFrame (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasRefinedExtSheaf A V hV ≅
      SheafOfModules.unit (i ⁻¹ᵁ V).toScheme.ringCatSheaf :=
  atlasRefinedExtConormalIso A j hV h ≪≫ atlasRefinedDualConormalSheafFrame A j hV h

/-- Literal component formula for the original determinant frame. -/
theorem normalDetSheafFrame_hom_eq_equationFrame (j : A.ι) :
    (A.normalDetSheafFrame j).hom =
      (Scheme.Modules.pullback (affineSourceChartMap i (A.U j) (A.affine j))).map
        (equationDualConormalTildeFrameAtIdeal (atlasEquationFamily A j)
          (atlasEquationFamily_regular A j) (A.ideal j)
          (atlasEquationFamily_ideal A j)).hom ≫
      (pullbackUnitIso (affineSourceChartMap i (A.U j) (A.affine j))).hom := by
  unfold RegularImmersionAtlas.normalDetSheafFrame
  rw [atlasConormalBasis_eq]
  rfl

/-- Literal component formula for the refined determinant frame. -/
theorem atlasRefinedDualConormalSheafFrame_hom (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (atlasRefinedDualConormalSheafFrame A j hV h).hom =
      (Scheme.Modules.pullback (affineSourceChartMap i V hV)).map
        (equationDualConormalTildeFrameAtIdeal (atlasEquationFamilyOn A j h)
          (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
          (atlasEquationFamilyOn_ideal A j hV h)).hom ≫
        (pullbackUnitIso (affineSourceChartMap i V hV)).hom := rfl

/-- Actual dual-conormal restriction in the original and restricted ordered
equation frames has exactly the canonical structure-module coefficient. -/
theorem atlasDualConormalTildeFrame_restriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).map
        (equationDualConormalTildeFrameAtIdeal (atlasEquationFamily A j)
          (atlasEquationFamily_regular A j) (A.ideal j)
          (atlasEquationFamily_ideal A j)).hom ≫
      (pullbackUnitIso (Spec.map (CommRingCat.ofHom
        (immersionQuotientRestriction i h)))).hom =
    atlasDualConormalTildeRestriction A j hV h ≫
      (equationDualConormalTildeFrameAtIdeal (atlasEquationFamilyOn A j h)
        (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
        (atlasEquationFamilyOn_ideal A j hV h)).hom := by
  exact equationDualConormalTildeFrameAtIdeal_restriction
    (Y.presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat (A.affine j) hV h) (atlasEquationFamily A j)
    (atlasEquationFamily_regular A j) (A.ideal j) (RingHom.ker (i.app V).hom)
    (atlasEquationFamily_ideal A j) (atlasEquationFamilyOn_ideal A j hV h)

/-- The original normal determinant frame commutes with the actual source
restriction, with its original equation ordering retained. -/
theorem normalDetSheafFrame_restriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).map
        (A.normalDetSheafFrame j).hom ≫
      (pullbackUnitIso (X.homOfLE (i.preimage_mono h))).hom =
    atlasDualConormalSourceRestriction A j hV h ≫
      (atlasRefinedDualConormalSheafFrame A j hV h).hom := by
  have actualResult := actualSourceSquareMap_frame_with_components
    (X.homOfLE (i.preimage_mono h))
    (affineSourceChartMap i (A.U j) (A.affine j)) (affineSourceChartMap i V hV)
    (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
    (affineSourceChartMap_restriction i (A.affine j) hV h)
    (equationDualConormalTildeFrameAtIdeal (atlasEquationFamily A j)
      (atlasEquationFamily_regular A j) (A.ideal j) (atlasEquationFamily_ideal A j)).hom
    (equationDualConormalTildeFrameAtIdeal (atlasEquationFamilyOn A j h)
      (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
      (atlasEquationFamilyOn_ideal A j hV h)).hom
    (atlasDualConormalTildeRestriction A j hV h)
    (A.normalDetSheafFrame j).hom (atlasRefinedDualConormalSheafFrame A j hV h).hom
    (atlasDualConormalSourceRestriction A j hV h)
    (normalDetSheafFrame_hom_eq_equationFrame A j)
    (atlasRefinedDualConormalSheafFrame_hom A j hV h)
    (atlasDualConormalSourceRestriction_eq A j hV h)
    (atlasDualConormalTildeFrame_restriction A j hV h)
  exact actualResult

/-- Literal component formula for the original Ext frame. -/
theorem atlasChartExtSheafFrame_hom (j : A.ι) :
    (atlasChartExtSheafFrame A j).hom =
      (atlasChartExtNormalDetSheafIso A j).hom ≫ (A.normalDetSheafFrame j).hom := rfl

/-- Literal component formula for the refined Ext frame. -/
theorem atlasRefinedExtSheafFrame_hom (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (atlasRefinedExtSheafFrame A j hV h).hom =
      (atlasRefinedExtConormalIso A j hV h).hom ≫
        (atlasRefinedDualConormalSheafFrame A j hV h).hom := rfl

/-- The original atlas frame restricts to the genuine refined frame through
the actual Ext restriction isomorphism. -/
theorem atlasChartExtSheafFrame_restriction (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).map
        (atlasChartExtSheafFrame A j).hom ≫
      (pullbackUnitIso (X.homOfLE (i.preimage_mono h))).hom =
    (atlasExtSourceRestrictionIso A j hV h).hom ≫
      (atlasRefinedExtSheafFrame A j hV h).hom := by
  have actualResult := pullbackFrame_comp_restriction
    (X.homOfLE (i.preimage_mono h))
    (atlasChartExtNormalDetSheafIso A j).hom (atlasRefinedExtConormalIso A j hV h).hom
    (atlasExtSourceRestriction A j hV h) (atlasDualConormalSourceRestriction A j hV h)
    (A.normalDetSheafFrame j).hom (atlasRefinedDualConormalSheafFrame A j hV h).hom
    (atlasChartExtSheafFrame A j).hom (atlasRefinedExtSheafFrame A j hV h).hom
    (atlasChartExtSheafFrame_hom A j) (atlasRefinedExtSheafFrame_hom A j hV h)
    (atlasChartExtNormalDetSheafIso_restriction A j hV h)
    (normalDetSheafFrame_restriction A j hV h)
  exact actualResult

end ArithCoh.SerreLambda
