module

public import RequestProject.DRR.MumfordS4Determinant
public import RequestProject.Moduli.DetCohomology
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The original S4 finite model, interpreted as a Moduli Čech determinant

This module eliminates the *target-object* ambiguity in the
Mumford--Čech bridge: a chosen S4 finite projective two-term model is
made into an actual `Moduli.TwoTermComplex`, retaining exactly the
original module terms, differential and projective-model data.

The class in the moduli API is computed with
`FractionRing (𝓞 K)`, not automatically with the number field `K`.
The project has two independently defined determinant classes for
different fraction fields. We prove the original S4 comparison in the
moduli convention down to the actual geometric H⁰ and H¹ modules.

The remaining field-change statement
`modDet (FractionRing (𝓞 K)) T = modDet K T`
is a separate mathematical/theorem-API obligation. It is *not*
justified by definitional equality. The module also does not
construct the comparison from the moduli family's Čech model to S4.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNCoh ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.MumfordS4ModuliModel

universe u

variable {R : Type u} [CommRing R]
  {C0 C1 : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {δ : C0 →ₗ[R] C1}

/-- The same **actual** S4 finite projective model viewed by the older
moduli two-term determinant API. No terms or differential are replaced. -/
noncomputable def ofFiniteProjectiveModel
    (M : FiniteProjectiveModel R δ) :
    ArithCoh.Moduli.TwoTermComplex.{u} R where
  P0 := M.P0
  P1 := M.P1
  ag0 := inferInstance
  mod0 := inferInstance
  fin0 := inferInstance
  ag1 := inferInstance
  mod1 := inferInstance
  fin1 := inferInstance
  d := M.d

/-- The conversion uses the literal original differential. -/
theorem ofFiniteProjectiveModel_d (M : FiniteProjectiveModel R δ) :
    (ofFiniteProjectiveModel M).d = M.d := rfl

variable [IsDomain R] [IsDedekindDomain R]

/-- The moduli class of this exact S4 model is the already defined model
class over the *same* canonical fraction ring. -/
theorem detComplexClass_ofFiniteProjectiveModel
    (M : FiniteProjectiveModel R δ) :
    ArithCoh.Moduli.detComplexClass (ofFiniteProjectiveModel M) =
      ArithCoh.DRR.modelLambdaClass (FractionRing R) M := rfl

section Curve

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (hL : LocallyRankOne L)

/-- Completely evaluates the actual moduli class of an S4 common-Čech
model using the *geometric* sheaf H⁰ and H¹ and the moduli fraction-field
convention. Cokernel torsion is retained. -/
theorem commonCech_moduli_det_eq_sheafDet
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C L)) :
    letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0) :=
      curve_HR_finite C L hL 0
    letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1) :=
      curve_HR_finite C L hL 1
    ArithCoh.Moduli.detComplexClass (ofFiniteProjectiveModel M) =
      ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 0) *
        (ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 1))⁻¹ := by
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0) :=
    curve_HR_finite C L hL 0
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1) :=
    curve_HR_finite C L hL 1
  have h0 :
      ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (ArithCoh.TwoTermH0 M.d) =
        ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 0) :=
    ArithCoh.DRR.modDet_congr (FractionRing (𝓞 K))
      (M.H0_equiv.trans (commonCechTruncationH0 C L))
  have h1 :
      ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (ArithCoh.TwoTermH1 M.d) =
        ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 1) :=
    ArithCoh.DRR.modDet_congr (FractionRing (𝓞 K))
      (M.H1_equiv.trans (commonCechTruncationH1 C L hL))
  calc
    ArithCoh.Moduli.detComplexClass (ofFiniteProjectiveModel M) =
        ArithCoh.DRR.modelLambdaClass (FractionRing (𝓞 K)) M :=
      detComplexClass_ofFiniteProjectiveModel M
    _ = ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (ArithCoh.TwoTermH0 M.d) *
        (ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (ArithCoh.TwoTermH1 M.d))⁻¹ :=
      ArithCoh.DRR.modelLambdaClass_eq_modelCohomology (FractionRing (𝓞 K)) M
    _ = ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 0) *
        (ArithCoh.DRR.modDet (FractionRing (𝓞 K))
          (HR (baseHom C.f) L 1))⁻¹ := by
      rw [h0, h1]

end Curve

end ArithCoh.DRR.MumfordS4ModuliModel
