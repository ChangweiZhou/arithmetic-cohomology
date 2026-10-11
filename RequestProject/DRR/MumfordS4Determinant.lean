module

public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.DRR.Divisor.CurveCrossEffect
public import RequestProject.DRR.ProjectAdapter

/-!
# The S4 finite-model determinant IS the arithmetic curve determinant class

This is a concrete bridge, not an independent equality hypothesis.

For an actual projective-flat arithmetic curve `C` and locally rank-one
sheaf `L`, the accepted S4 finite projective model of the original
common Čech truncation carries *actual* comparison maps
`M.H0_equiv` and `M.H1_equiv`. The repo's already proved
`commonCechTruncationH0/H1` identify the target cohomology with the
original geometric `HR (baseHom C.f) L q` (including degree-one
torsion).

We use these four real maps and the accepted determinant functor's
isomorphism invariance to show that the **same** number-field-valued
model determinant is exactly the original geometric `curveLambda`.
No GAGA, Mumford normalization, global GRR, acyclicity, or metric input.

The independent `Moduli.detComplexClass` uses the specifically chosen
`FractionRing (𝓞 K)`, whereas the original geometric `curveLambda`
uses `K`. Their equality needs a separate fraction-field-independence
argument; this file does NOT assert they are definitionally equal.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNCoh ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.MumfordS4Determinant

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (hL : LocallyRankOne L)

/-- An actual S4 finite model has the same determinant class as the
geometric cohomology of the original curve, with no additional data.

This uses the original *kernel* AND full *cokernel* (including torsion),
rather than dropping degree one or replacing it with a free-model
approximation. -/
theorem commonCech_modelLambda_eq_curveLambda
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C L)) :
    ArithCoh.DRR.modelLambdaClass K M =
      curveLambda C L hL := by
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0) :=
    curve_HR_finite C L hL 0
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1) :=
    curve_HR_finite C L hL 1
  have h0 :
      ArithCoh.DRR.modDet K (ArithCoh.TwoTermH0 M.d) =
        ArithCoh.DRR.modDet K (HR (baseHom C.f) L 0) :=
    ArithCoh.DRR.modDet_congr K
      (M.H0_equiv.trans (commonCechTruncationH0 C L))
  have h1 :
      ArithCoh.DRR.modDet K (ArithCoh.TwoTermH1 M.d) =
        ArithCoh.DRR.modDet K (HR (baseHom C.f) L 1) :=
    ArithCoh.DRR.modDet_congr K
      (M.H1_equiv.trans (commonCechTruncationH1 C L hL))
  calc
    ArithCoh.DRR.modelLambdaClass K M =
        ArithCoh.DRR.modDet K (ArithCoh.TwoTermH0 M.d) *
          (ArithCoh.DRR.modDet K (ArithCoh.TwoTermH1 M.d))⁻¹ :=
      ArithCoh.DRR.modelLambdaClass_eq_modelCohomology K M
    _ = ArithCoh.DRR.modDet K (HR (baseHom C.f) L 0) *
          (ArithCoh.DRR.modDet K (HR (baseHom C.f) L 1))⁻¹ := by
      rw [h0, h1]
    _ = curveLambda C L hL := rfl

/-- The actual S4 *chosen* common Čech model instantiates the previous
theorem. Its existence and original geometric map are already proved
in `SerreLambda.CommonCechFiniteModel`. -/
theorem chosen_commonCech_modelLambda_eq_curveLambda :
    ArithCoh.DRR.modelLambdaClass K (commonCechFiniteModel C L hL) =
      curveLambda C L hL :=
  commonCech_modelLambda_eq_curveLambda C L hL
    (commonCechFiniteModel C L hL)

end ArithCoh.DRR.MumfordS4Determinant
