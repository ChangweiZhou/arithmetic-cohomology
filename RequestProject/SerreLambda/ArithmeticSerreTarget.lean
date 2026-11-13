module

public import RequestProject.SerreLambda.LineInverseFrames
public import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
public import RequestProject.RelativeCanonical.ArithmeticAdjunctionLine

/-! The actual geometric Serre target is fixed independently of the S3B
resolution and Ext coordinates: the existing adjunction candidate tensored
with an actual inverse of L, certified by tensor evaluation. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom

section Inverse
variable {X : Scheme.{0}} (L : X.Modules) (hL : LocallyRankOne L)

/-- Actual original line-frame neighborhoods, chosen from the supplied local rank-one property. -/
def lineInverseCover (x : X) : X.Opens := (hL x).choose

/-- The corresponding genuine local trivialization of L. -/
def lineInverseOriginalFrame (x : X) :
    L.restrict (lineInverseCover L hL x).ι ≅
      SheafOfModules.unit (lineInverseCover L hL x).toScheme.ringCatSheaf :=
  ((hL x).choose_spec.2).some

/-- These are coordinates of the original L frame, before constructing its inverse. -/
def lineInverseOriginalCoordinates (x : X) : ModuleTrivialOn L (lineInverseCover L hL x) :=
  lineCoordinatesOfRestrictionIso (lineInverseOriginalFrame L hL x)

theorem lineInverseCover_covers : (⨆ x, lineInverseCover L hL x) = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, (hL x).choose_spec.1⟩

/-- The actual inverse line sheaf associated with the supplied genuine frames. -/
def lineInverse : X.Modules :=
  lineInverseOfFrames (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL)

/-- The inverse is certified by a genuine tensor evaluation isomorphism. -/
def lineInverseEvaluation :
    sheafTensor L (lineInverse L hL) ≅ SheafOfModules.unit X.ringCatSheaf :=
  lineInverseEvaluationIso (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL)
    (lineInverseCover_covers L hL)

theorem lineInverse_locallyRankOne : LocallyRankOne (lineInverse L hL) :=
  lineInverseOfFrames_locallyRankOne (lineInverseCover L hL)
    (lineInverseOriginalCoordinates L hL) (lineInverseCover_covers L hL)

end Inverse

variable {K : Type} [Field K] [NumberField K]

/-- The independently defined geometric target of the arithmetic Serre comparison. -/
def arithmeticSerreTarget (C : LCIProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) : C.X.Modules :=
  sheafTensor (omegaAdj C) (lineInverse L hL)

/-- The target is a genuine invertible module sheaf. -/
theorem arithmeticSerreTarget_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    LocallyRankOne (arithmeticSerreTarget C L hL) :=
  sheafTensor_locallyRankOne _ _ (omegaAdj_locallyRankOne C) (lineInverse_locallyRankOne L hL)

end ArithCoh.SerreLambda
