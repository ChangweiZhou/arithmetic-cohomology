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

/-- The original top-Ext adjunction is an actual invertible line
sheaf over the original arithmetic curve. This follows from the
CONSTRUCTED comparison with the pre-existing lci geometric
adjunction line, rather than by assuming a rank-one Ext carrier. -/
theorem arithmeticOriginalTopExtAdjunction_locallyRankOne :
    LocallyRankOne (arithmeticOriginalTopExtAdjunction C) :=
  locallyRankOne_of_iso (arithmeticOriginalTopExtAdjunctionIso C)
    (omegaAdj_locallyRankOne C)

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

/-- On EVERY common ambient affine refinement, the transition of the
same original Yoneda top-Ext fundamental class is exactly the determinant
of the ACTUAL equation-change matrix of C.regularImmersion, pulled back
along the ORIGINAL closed embedding. This keeps the order and sign of
the equation matrix fixed by the original S6 normalization. -/
theorem arithmeticOriginalTopExtTransition_equation_det
    (j k : C.regularImmersion.ι)
    {V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens}
    (hV : IsAffineOpen V)
    (hj : V ≤ C.regularImmersion.U j)
    (hk : V ≤ C.regularImmersion.U k) :
    resO (le_inf (C.embedding.preimage_mono hj)
        (C.embedding.preimage_mono hk))
      ((atlasExtCocycle C.regularImmersion).transition j k) =
    (C.embedding.app V).hom
      (atlasEquationMatrix C.regularImmersion j k hV hj hk).det := by
  rw [atlasExtCocycle_eq_normal C.regularImmersion]
  exact atlasNormalDeterminantCocycle_equation_matrix
    C.regularImmersion j k hj hk
      (atlasEquationMatrix C.regularImmersion j k hV hj hk)
      (atlasEquationMatrix_spec C.regularImmersion j k hV hj hk)

/-- The original top-Ext sheaf on a common affine source refinement
identifies with the SAME original global normal-determinant line,
using the actual restriction map from its original Yoneda model. -/
def arithmeticOriginalTopExtRefinedNormalIso
    (j : C.regularImmersion.ι)
    {V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens}
    (hV : IsAffineOpen V) (h : V ≤ C.regularImmersion.U j) :
    atlasRefinedExtSheaf C.regularImmersion V hV ≅
      (arithmeticNormalDeterminant C).restrict (C.embedding ⁻¹ᵁ V).ι :=
  atlasRefinedExtNormalLineIso C.regularImmersion j hV h

/-- Two independent original equation charts define the SAME
top-Ext/normal-line comparison after passage to a common original
ambient affine refinement. This is actual morphism equality, not
isomorphism of two arbitrary rank-one fibres. -/
theorem arithmeticOriginalTopExtRefinedNormalIso_independent
    (j k : C.regularImmersion.ι)
    {V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens}
    (hV : IsAffineOpen V)
    (hj : V ≤ C.regularImmersion.U j)
    (hk : V ≤ C.regularImmersion.U k) :
    arithmeticOriginalTopExtRefinedNormalIso C j hV hj =
      arithmeticOriginalTopExtRefinedNormalIso C k hV hk :=
  atlasRefinedExtNormalLineIso_independent C.regularImmersion
    j k hV hj hk


/-- The actual original top-Ext FUNDAMENTAL-CLASS line evaluates
canonically against the actual conormal determinant. This is the
GLOBAL evaluation map from the existing S6 Yoneda-versus-normal
comparison followed by the S5B inverse-determinant evaluation;
the scalar is therefore fixed to the original coordinate-one
normalization rather than selected freely. -/
def arithmeticOriginalTopExtConormalEvaluation :
    sheafTensor (arithmeticConormalDeterminant C)
      (arithmeticOriginalTopExtDescent C) ≅
    SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (Iso.refl (arithmeticConormalDeterminant C))
    (arithmeticOriginalTopExtNormalIso C) ≪≫
      arithmeticConormalDeterminantEvaluation C

/-- The inverse ordering of the SAME original determinant
evaluation uses the already established normal-determinant
cocycle convention, without changing the Yoneda sign. -/
def arithmeticOriginalTopExtConormalEvaluationReverse :
    sheafTensor (arithmeticOriginalTopExtDescent C)
      (arithmeticConormalDeterminant C) ≅
    SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (arithmeticOriginalTopExtNormalIso C)
    (Iso.refl (arithmeticConormalDeterminant C)) ≪≫
      normalDeterminantEvaluationIso
        (conormalCover C) (conormalCoordinates C)
        C.regularImmersion.cover


end ArithCoh.RelativeCanonical
