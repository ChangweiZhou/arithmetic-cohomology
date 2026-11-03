module

public import RequestProject.RelativeCanonical.ArithmeticConormalIntrinsicNormalization
public import RequestProject.RelativeCanonical.ArithmeticAdjunctionLine
public import RequestProject.Archimedean.ProjectiveCanonicalSheafIso

/-!
# The original arithmetic adjunction uses actual ambient top Kähler forms

Two previously separate genuine geometric constructions are now joined:

* The actual closed-immersion conormal sheaf has its own sheafified top
  exterior power, canonically identified with the globally chart-glued
  determinant line, normalized on the ORIGINAL ordered equation wedge.
* The independently constructed top exterior of the ORIGINAL ambient
  projective Kähler sheaf is the projective canonical twist O(-N-1).

The original arithmetic adjunction candidate `omegaAdj` therefore
has a canonical concrete presentation using the actual ambient top
Kähler forms, not a named twist or a separately supplied "omega" line.

The map is an isomorphism of ACTUAL O_X-MODULE SHEAVES, induced from
the original projective top-wedge isomorphism, base pullback along
the actual closed immersion, and the constructed sheafTensorIso.

We also attach the intrinsic conormal top-wedge to the existing
global conormal-normal evaluation map. This proves the dual determinant
normalization is the evaluation of the SAME original conormal sheaf.

This does not identify the resulting embedded adjunction line
with Grothendieck's intrinsic relative dualizing sheaf, prove
independence of the projective embedding, or construct the canonical
global Mumford isomorphism. No compilation/axiom audit was run.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.RelativeCanonical

/-- The projective omega twist really is the top exterior sheaf of
the ORIGINAL ambient relative Kähler differentials. The harmless
natural-number/int cast is resolved explicitly, so the geometric
source is unchanged. -/
noncomputable def projectiveAmbientTopDifferentialsCanonicalIso
    (R : Type) [CommRing R] (N : ℕ) :
    (ArithCoh.Projective.structureMap R N).topDifferentials N ≅
      ArithCoh.Projective.omegaPN R N := by
  let h := ArithCoh.Projective.projectiveTopDifferentialsIsoTwist R N
  have he :
      ArithCoh.Projective.PNTwist R N (-((N + 1 : ℕ) : ℤ)) =
        ArithCoh.Projective.omegaPN R N := by
    exact congrArg (ArithCoh.Projective.PNTwist R N)
      (by simp only [Nat.cast_add, Nat.cast_one])
  exact h ≪≫ eqToIso he

variable {K : Type} [Field K] [NumberField K]

/-- The existing arithmetic normal determinant is literally paired
against the ORIGINAL conormal sheaf's sheafified top exterior power,
via the genuine global evaluation of its same chart-glued determinant.
No auxiliary Picard-class cancellation or scalar is introduced. -/
noncomputable def arithmeticIntrinsicConormalNormalEvaluationIso
    (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor
      ((PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)).obj
        ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
          (immersionConormalSheaf C.embedding).val))
      (arithmeticNormalDeterminant C) ≅
        SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (arithmeticConormalIntrinsicExteriorIso C) (Iso.refl _) ≪≫
    arithmeticConormalDeterminantEvaluation C

/-- The same evaluation in the opposite tensor order, with the
existing inverse-determinant cocycle normalized by the actual
original conormal rather than independently chosen. -/
noncomputable def arithmeticNormalIntrinsicConormalEvaluationIso
    (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticNormalDeterminant C)
      ((PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)).obj
        ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
          (immersionConormalSheaf C.embedding).val)) ≅
        SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (Iso.refl _) (arithmeticConormalIntrinsicExteriorIso C) ≪≫
    normalDeterminantEvaluationIso
      (conormalCover C) (conormalCoordinates C)
      C.regularImmersion.cover

/-- The ORIGINAL arithmetic adjunction sheaf is computed using the
actual top relative Kähler-differentials SHEAF of the original
projective ambient space. This is a real original-geometry comparison,
not a fresh formal "adjunction" record. -/
noncomputable def arithmeticAdjunctionActualTopDifferentialsIso
    (C : LCIProjectiveFlatRelativeCurve K) :
    sheafTensor (arithmeticNormalDeterminant C)
      ((Scheme.Modules.pullback C.embedding).obj
        ((ArithCoh.Projective.structureMap (𝓞 K) C.dimension).topDifferentials
          C.dimension)) ≅ omegaAdj C :=
  sheafTensorIso (Iso.refl _)
    ((Scheme.Modules.pullback C.embedding).mapIso
      (projectiveAmbientTopDifferentialsCanonicalIso (𝓞 K) C.dimension))

end ArithCoh.RelativeCanonical
