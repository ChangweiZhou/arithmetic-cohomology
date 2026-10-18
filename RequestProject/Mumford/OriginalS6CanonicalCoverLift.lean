module

public import RequestProject.Mumford.OriginalS6CanonicalCoverDeterminant
public import RequestProject.SerreLambda.CurveCoverModelLift

/-!
# Place the ORIGINAL S6 determinant model on ANY genuine affine cover

The previous module instantiated the native
`curveCoverModelDeterminant` for omega, omega squared and the
original S6 finite determinant line. The existing repository also
has a stronger geometric producer, `curveCoverModelLift`:

  - start with the original `commonCechFiniteModel C L hL`;
  - realize it on the original projective anchor Čech cover;
  - lift its ACTUAL augmentation through section restriction to any
    finite affine cover U of the same original arithmetic curve;
  - keep P0, P1, their differential and their determinant lattices
    LITERALLY the same.

This supplies a canonical-in-the-original-model finite-projective
Čech model on each cover. The map is a genuine projective lift on
the original geometric sheaf, not an arbitrary chosen equivalence
of determinant lines.

The main theorem proves that the resulting geometric atlas-to-S6
determinant comparison is the IDENTITY on the original S6 line.
Its proof is the native `curveCoverModelLift_witness`, determinant
homotopy uniqueness, composition and identity of the integral cone
determinant; it does NOT supply the identity as an assumption.

This closes the normalized model-change factor on the chosen S6
line on all affine covers, modulo Lean kernel verification. It does
NOT identify the resulting S6 divisor quotient determinants with
their localized exterior norm maps, manufacture a Mumford-13
isomorphism or prove an archimedean metric identity.

SOURCE CANDIDATE, NO Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- Genuine finite-projective O_K-model of the SAME original arithmetic
S6 determinant on an arbitrary finite affine atlas U, obtained through
the existing true geometric section-restriction lift. -/
noncomputable def originalS6ModelOnCover (U : FiniteAffineCover C.X) :
    FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) L U) := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelLift L (baseHom C.f) U
    (originalS6AnchorModel C L hL)

/-- The finite first projective term is EXACTLY the original selected
S6 first term, not a merely isomorphic or rank-equal replacement. -/
theorem originalS6ModelOnCover_P0 (U : FiniteAffineCover C.X) :
    (originalS6ModelOnCover C L hL U).P0 =
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0 := rfl

/-- The second projective term is also exactly retained. -/
theorem originalS6ModelOnCover_P1 (U : FiniteAffineCover C.X) :
    (originalS6ModelOnCover C L hL U).P1 =
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1 := rfl

/-- The actual integral differential is unmodified by moving the
original S6 finite model to the arbitrary geometric cover. -/
theorem originalS6ModelOnCover_d (U : FiniteAffineCover C.X) :
    (originalS6ModelOnCover C L hL U).d =
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d := rfl

/-- The original chosen S6 determinant frame in degree zero,
now viewed as a frame of the IDENTICAL term on the new atlas. -/
noncomputable def originalS6AtlasFrame0 (U : FiniteAffineCover C.X) :
    IntegralDeterminantData (𝓞 K) K
      (originalS6ModelOnCover C L hL U).P0 :=
  integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0

/-- Same original S6 degree-one frame and integral lattice. -/
noncomputable def originalS6AtlasFrame1 (U : FiniteAffineCover C.X) :
    IntegralDeterminantData (𝓞 K) K
      (originalS6ModelOnCover C L hL U).P1 :=
  integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1

/-- Compare the genuine lifted atlas model with the SAME original
S6 line, using the source-constructed cone determinant transport. -/
noncomputable def originalS6AtlasLiftDeterminant (U : FiniteAffineCover C.X) :
    LambdaLine
      (originalS6AtlasFrame0 C L hL U).lattice
      (originalS6AtlasFrame1 C L hL U).lattice
        ≃ₗ[𝓞 K] arithmeticLambdaLine C L hL :=
  originalS6AtlasDeterminant C L hL (originalS6ModelOnCover C L hL U)
    (originalS6AtlasFrame0 C L hL U)
    (originalS6AtlasFrame1 C L hL U)

/-- The atlas-to-S6 determinant map of this *retained* original finite
model is exactly the identity on the ORIGINAL integral line.

No arbitrary scalar, Picard-class equation or determinant isomorphism
is used: the witness comes from the original projective lift, the
native determinant comparison is homotopy-invariant, and the
original three-model determinant square is transitive. -/
theorem originalS6AtlasLiftDeterminant_eq_refl
    (U : FiniteAffineCover C.X) :
    originalS6AtlasLiftDeterminant C L hL U =
      LinearEquiv.refl (𝓞 K) (arithmeticLambdaLine C L hL) := by
  letI : C.X.IsSeparated :=
    ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
      C.toProjectiveFlatRelativeCurve
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  let A := originalS6AnchorModel C L hL
  let B := originalS6ModelOnCover C L hL U
  let p0 := integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0
  let p1 := integralDeterminantData (𝓞 K) K
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1
  have hAB :
      curveCoverModelDeterminant L (baseHom C.f) A B p0 p1 p0 p1 =
        LinearEquiv.refl (𝓞 K) (LambdaLine p0.lattice p1.lattice) := by
    have h := curveCoverModelDeterminant_unique L (baseHom C.f)
      A B p0 p1 p0 p1 (TwoTermHom.id A.d)
      (isQuasiIso_id A.d)
      (curveCoverModelLift_witness L (baseHom C.f) U A)
    exact h.symm.trans (twoTermDetTransport_id p0 p1 A.d)
  have hABA := curveCoverModelDeterminant_comp L (baseHom C.f)
    A B A p0 p1 p0 p1 p0 p1
  have hAA := curveCoverModelDeterminant_id L (baseHom C.f) A p0 p1
  rw [hAB, LinearEquiv.refl_trans, hAA] at hABA
  exact hABA

/-- In particular the original omega Hodge/dualizing determinant
lattice is already its literal S6 line on ANY actual affine cover. -/
noncomputable def originalOmegaS6OnCover (U : FiniteAffineCover C.X) :
    FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U) :=
  originalS6ModelOnCover C (omegaLine C).sheaf (omegaLine C).rankOne U

/-- The same construction applies to the ORIGINAL omega-squared
determinant, the non-tautological Mumford-13 source. -/
noncomputable def originalOmegaSquaredS6OnCover (U : FiniteAffineCover C.X) :
    FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) U) :=
  originalS6ModelOnCover C (omegaSquaredSheaf C)
    (omegaSquared_locallyRankOne C) U

end ArithCoh.Mumford.OriginalS6Divisor
