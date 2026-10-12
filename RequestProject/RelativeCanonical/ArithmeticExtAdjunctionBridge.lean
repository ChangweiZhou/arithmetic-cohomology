module

public import RequestProject.RelativeCanonical.ArithmeticAdjunctionCommonCharts
public import RequestProject.SerreLambda.ExtAtlasDescentComparison

/-!
# Original regular-immersion Yoneda Ext → global arithmetic adjunction

The existing S6/SerreLambda construction `atlasExtDescentLine` glues the
ACTUAL chartwise Yoneda top-Ext sheaves, on the original geometric
embedding's source. Independently, `atlasExtCocycle_eq_normal` proves
that its transition is the inverse determinant of the ACTUAL conormal
frame change, including the original equation-change determinant
and exterior/Yoneda sign normalization.

The S5B global `arithmeticNormalDeterminant C` is independently
constructed from `C.regularImmersion.globalConormalFrame`. We identify
the two for the SAME `C.regularImmersion`: there is no external Ext
generator, independent normal-frame atlas, Picard-class assertion or
undetermined comparison scalar.

The actual original projective canonical sheaf O(-N-1) is then tensored
with the original top-Ext descent line. This yields an *actual*
sheaf isomorphism to the already constructed global `omegaAdj C`,
and hence to the explicit common equation/projective chart cocycle
of `ArithmeticAdjunctionCommonCharts`.

This discharges an important Ext-vs-normal-determinant GLUING
comparison for the ORIGINAL arithmetic lci model. It does NOT
identify `omegaAdj C` with the intrinsic relative Grothendieck
dualizing complex for an arbitrary projective embedding. That
fundamental-class/trace identification, canonical Mumford section,
finite orders and Quillen metric comparison remain separate.

SOURCE CANDIDATE ONLY. No Lean/Lake compilation, Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom ArithCoh.SerreLambda
namespace ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

private instance originalClosedEmbedding :
    IsClosedImmersion C.embedding := C.closed

private instance originalEmbeddingIdealQuasicoherent :
    (immersionIdealSheaf C.embedding).IsQuasicoherent :=
  arithmeticIdeal_isQuasicoherent C.toProjectiveFlatRelativeCurve

/-- The original S5B and S6 regular-immersion atlases use LITERALLY
the same source cover: preimages of the actual original ambient
affine equation charts. -/
theorem arithmeticConormalCover_eq_extAtlas :
    conormalCover C = atlasConormalCover C.regularImmersion := rfl

/-- The rank-c conormal coordinates on the arithmetic model are the
actual atlas frames used for the original Yoneda Ext comparison.
No independent basis or equation-change matrix is introduced here. -/
theorem arithmeticConormalCoordinates_eq_extAtlas :
    conormalCoordinates C = atlasConormalCoordinates C.regularImmersion := by
  funext j
  rfl

/-- This is the same global O_X-module SHEAF descended from the actual
Yoneda top-Ext modules of the original regular-immersion equations. -/
def arithmeticOriginalTopExtDescent : C.X.Modules :=
  atlasExtDescentLine C.regularImmersion

/-- Identification of genuine original top-Ext descent with the
INDEPENDENTLY constructed S5B inverse-conormal determinant sheaf.
The map comes from the proved Yoneda equation change, not just
rank-one freeness. -/
def arithmeticOriginalTopExtNormalIso :
    arithmeticOriginalTopExtDescent C ≅
      arithmeticNormalDeterminant C := by
  change atlasExtDescentLine C.regularImmersion ≅
    normalDeterminantLine (atlasConormalCover C.regularImmersion)
      (atlasConormalCoordinates C.regularImmersion)
  exact atlasExtDescentNormalIso C.regularImmersion

/-- The original local top-Ext SHEAF on each genuine regular-equation
chart is identified with the restriction of the SAME global top-Ext
descent; this uses the independently established source restriction
and Yoneda fundamental-class transport. -/
def arithmeticOriginalTopExtChartIso
    (j : C.regularImmersion.ι) :
    atlasChartExtSheaf C.regularImmersion j ≅
      (arithmeticOriginalTopExtDescent C).restrict (conormalCover C j).ι :=
  atlasExtDescentChartIso C.regularImmersion j

/-- The actual top-Ext chart sheaf also compares with the exact original
inverse conormal determinant line, without an arbitrary frame unit. -/
def arithmeticOriginalTopExtChartNormalIso
    (j : C.regularImmersion.ι) :
    atlasChartExtSheaf C.regularImmersion j ≅
      (arithmeticNormalDeterminant C).restrict (conormalCover C j).ι :=
  arithmeticOriginalTopExtChartIso C j ≪≫
    (Scheme.Modules.restrictFunctor (conormalCover C j).ι).mapIso
      (arithmeticOriginalTopExtNormalIso C)

/-- A GLOBAL original Ext-based adjunction line: actual local top-Ext
descent, tensored with the ORIGINAL ambient projective canonical
O(-N-1), pulled back through the real closed embedding. -/
def arithmeticOriginalTopExtAdjunction : C.X.Modules :=
  sheafTensor (arithmeticOriginalTopExtDescent C)
    (arithmeticAmbientCanonical C)

/-- The Ext-based adjunction and the original conormal-determinant
adjunction are ACTUALLY isomorphic as module sheaves, using the proved
original Yoneda/conormal determinant comparison as the first factor
and the identity on the original ambient canonical as the second. -/
def arithmeticOriginalTopExtAdjunctionIso :
    arithmeticOriginalTopExtAdjunction C ≅ omegaAdj C :=
  sheafTensorIso (arithmeticOriginalTopExtNormalIso C)
    (Iso.refl (arithmeticAmbientCanonical C))

/-- The ORIGINAL global Ext adjunction inherits the forced transition
of the real common regular-equation/projective-coordinate atlas.
Thus the genuinely constructed Yoneda fundamental-class determinant
and original O(-N-1) each contribute their own geometric factor. -/
def arithmeticOriginalTopExtAdjunctionCommonChartIso :
    arithmeticOriginalTopExtAdjunction C ≅
      chartModule (arithmeticAdjunctionCommonOpen C)
        (arithmeticAdjunctionCommonCocycle C) :=
  arithmeticOriginalTopExtAdjunctionIso C ≪≫
    arithmeticAdjunctionCommonChartIso C

end ArithCoh.RelativeCanonical
