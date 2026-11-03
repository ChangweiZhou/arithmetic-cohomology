module

public import RequestProject.SerreLambda.CurveCoverGeometricModels
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasOKRefinement
public import RequestProject.DRR.MumfordCanonicalDivisorCrossEffect

/-!
# Original S6 integral determinant: any actual curve atlas to the same S6 line

The original Mumford divisor-norm program needs a CANONICAL integral
comparison between the determinant of cohomology on ANY genuine affine
atlas of omega (or omega squared) and the EXISTING original S6
`arithmeticLambdaLine C L hL`.

The native repository ALREADY constructs this map. In particular:

* `CurveCoverModelComparison.curveCoverModelDeterminant` is a true
  R-linear determinant-line equivalence of two finite projective
  models on independent affine covers. It is induced by actual Cech
  restriction and integral cone determinant transport.
* `CurveCoverGeometricModels.curveAnchorOrderedModel` realizes the
  ORIGINAL S6 `commonCechFiniteModel` on the actual geometric
  anchor atlas, respecting the signed alternating/ordered convention.
* `CurveCoverGeometricModels.coverToCommonCechModel_sourceDeterminant`
  equates the atlas comparison with the original S4 determinant
  comparison on the same arithmetic `commonCechTruncation`.

This file INSTANTIATES these existing native results with the SAME
original LCI arithmetic curve. It does NOT introduce a new Picard
dictionary or a new determinant construction.

The map `originalS6AtlasDeterminant` is an actual O_K-LINEAR
equivalence from any finite projective Cech model on any original
affine cover to the original `arithmeticLambdaLine C L hL`.
Its precise graded sign and lattice normalization are inherited from
the already constructed native cone and anchor comparisons.

`originalS6AtlasDeterminant_natural` proves consistency across
three independently chosen actual atlas models BEFORE specializing
to omega/omega². The map remains anchored to the original S6
chosen finite-model line. This closes the atlas-dependence of the
*determinant line comparison* at the source level; it does NOT
identify the norm of a finite Cartier divisor, prove the
multiplication naturality of norm maps or obtain Mumford-13.

SOURCE-ONLY candidate. No compilation or axiom audit was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.CriticalPath

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The ACTUAL original chosen S6 model on the original arithmetic
curve, not an independently selected generic-fibre determinant. -/
private abbrev chosenS6Model :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL

private abbrev chosenS6Frame0 :=
  integralDeterminantData (𝓞 K) K (chosenS6Model C L hL).P0

private abbrev chosenS6Frame1 :=
  integralDeterminantData (𝓞 K) K (chosenS6Model C L hL).P1

/-- An original arithmetic S6 model realized on the literal
projective embedding's affine anchor cover. -/
noncomputable def originalS6AnchorModel :=
  curveAnchorOrderedModel C.toProjectiveFlatRelativeCurve L
    (chosenS6Model C L hL)

/-- Genuine normalized O_K-linear determinant comparison from an
arbitrary finite-projective *geometric* Cech model of the SAME
original line sheaf to the chosen arithmetic S6 determinant line.

No comparison scalar, line isomorphism or Picard equality is supplied:
the map is exactly the previously proved geometric cover-model
determinant transport into the original S6 anchor model. -/
noncomputable def originalS6AtlasDeterminant
    {U : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L U))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      arithmeticLambdaLine C L hL := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant L (baseHom C.f)
    M (originalS6AnchorModel C L hL)
    p0 p1 (chosenS6Frame0 C L hL) (chosenS6Frame1 C L hL)

/-- The comparison between TWO independently chosen geometric atlas
models is not a new input: it is the native cross-cover determinant
constructed from actual Cech restriction and finite projective lift. -/
noncomputable def originalS6TwoAtlasDeterminant
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      LambdaLine q0.lattice q1.lattice := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant L (baseHom C.f)
    M N p0 p1 q0 q1

/-- The ORIGINAL S6 target of the atlas determinant comparison is
INDEPENDENT OF THE COVER AND OF THE FINITE MODEL, as an equality of
ACTUAL integral maps, not merely equal Picard classes.

The required triangle is an instance of the native geometric
three-cover determinant composition theorem, whose coherence follows
from genuine Cech homotopies on a further common refinement. -/
theorem originalS6AtlasDeterminant_natural
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (originalS6TwoAtlasDeterminant C L hL M N p0 p1 q0 q1).trans
        (originalS6AtlasDeterminant C L hL N q0 q1) =
      originalS6AtlasDeterminant C L hL M p0 p1 := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant_comp L (baseHom C.f)
    M N (originalS6AnchorModel C L hL)
    p0 p1 q0 q1 (chosenS6Frame0 C L hL)
    (chosenS6Frame1 C L hL)

/-- The atlas-to-S6 comparison is LITERALLY the original S4
determinant map of the corresponding finite-projective models over
the same original `commonCechTruncation`, after the repository's
already constructed geometric anchor realization. This pins the
finite model's graded sign and normalizing scalar. -/
theorem originalS6AtlasDeterminant_eq_originalS4
    {U : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L U))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    originalS6AtlasDeterminant C L hL M p0 p1 =
      modelDeterminantComparison
        (coverToCommonCechModel C.toProjectiveFlatRelativeCurve L hL M)
        (chosenS6Model C L hL) p0 p1
        (chosenS6Frame0 C L hL) (chosenS6Frame1 C L hL) := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact coverToCommonCechModel_sourceDeterminant
    C.toProjectiveFlatRelativeCurve L hL M p0 p1
      (chosenS6Model C L hL)
      (chosenS6Frame0 C L hL) (chosenS6Frame1 C L hL)

/-- The ORIGINAL `omega` determinant is now a specialization of the
same normalized atlas-to-S6 map, not a freely chosen Hodge frame. -/
noncomputable def originalOmegaS6AtlasDeterminant
    {U : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      dualizingLambdaLine C :=
  originalS6AtlasDeterminant C (omegaLine C).sheaf
    (omegaLine C).rankOne M p0 p1

/-- The ORIGINAL omega-squared determinant uses exactly the same
geometric construction and comparison conventions. -/
noncomputable def originalOmegaSquaredS6AtlasDeterminant
    {U : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) U))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      omegaSquaredLambdaLine C :=
  originalS6AtlasDeterminant C (omegaSquaredSheaf C)
    (omegaSquared_locallyRankOne C) M p0 p1

end ArithCoh.Mumford.OriginalS6Divisor
