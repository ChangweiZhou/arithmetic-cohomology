module

public import RequestProject.DRR.MumfordAbsoluteBridge
public import RequestProject.Moduli.DetCohomology

/-!
# Concrete Čech Hodge-class specialization of the Mumford/absolute-DRR bridge

The previous Mumford bridge had an opaque `hHodge` equality of Picard
classes. This module unfolds the moduli Hodge system to the existing
Knudsen--Mumford `detComplexClass` of the actual supplied two-term Čech
complex (`Moduli.DetCohomology`), and then transports the result to the
curve determinant using ONE explicit comparison obligation:

  detComplexClass (inp.cech F) = (unitLine C).lambda C.

That equality is *not* proved in this module: it must be obtained from a
geometric comparison of the Čech model with the actual arithmetic-curve
cohomology model (using S6 when available). The Deligne and discriminant
classes and the global Mumford powered/odd data are independent inputs.
Nothing here manufactures the Mumford isomorphism from Picard identities.

The conclusion is the original horizontal DRR formula with exponent +6
and discriminant sign +1, at the actual `CommRing.Pic (𝓞 K)` level.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordTwoTorsion
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue

namespace ArithCoh.DRR.MumfordCechBridge

/-- On a Dedekind arithmetic base, the actual moduli Hodge-system class
is exactly the determinant class of its `DetCohomologyInput` Čech complex.
The only comparison assumption identifies that concrete complex's
determinant with the separately built arithmetic-curve determinant. -/
theorem curve_hodge_identification_of_cech
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (F : StableFamily P.stable (𝓞 K))
    (hCech : detComplexClass (inp.cech F) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve) :
    (hodgeSystem P inp).bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve := by
  exact (hodgeSystem_bundle_dedekind P inp F).trans hCech

/-- Global Mumford gluing plus the actual Čech/curve determinant comparison
gives precisely the previously missing normalization used by absolute DRR.
The Hodge field is no longer an arbitrary equivalence of Picard classes. -/
theorem curve_normalization_of_cech_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P
      (mumfordDataOfDetCohomology P inp deligne discriminant) K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hCech : detComplexClass (inp.cech F) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve)
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta := by
  have hHodge :
      (mumfordDataOfDetCohomology P inp deligne discriminant).hodge.bundle F =
        (unitLine C.toProjectiveFlatRelativeCurve).lambda
          C.toProjectiveFlatRelativeCurve :=
    curve_hodge_identification_of_cech C P inp F hCech
  exact MumfordAbsoluteBridge.curve_normalization_of_global_mumford
    C P _ F I0 Pdl Dd dict h2 hodd kappa delta
    hHodge hDeligne hDiscriminant

/-- The class-level positive horizontal-twist DRR is now obtained from
the concrete moduli Čech determinant and its comparison to the arithmetic
curve model; it still requires global Mumford geometric data. -/
theorem absoluteRR_up_of_cech_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P
      (mumfordDataOfDetCohomology P inp deligne discriminant) K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hCech : detComplexClass (inp.cech F) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve)
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta)
    (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).upIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ n) ^ 6 :=
  absoluteRR_up_of_mumford C E kappa delta
    (curve_normalization_of_cech_global_mumford C P inp deligne discriminant F
      I0 Pdl Dd dict h2 hodd kappa delta hCech hDeligne hDiscriminant) n

/-- The corresponding negative horizontal-twist DRR, with the same
concrete Čech Hodge class and no new Mumford or metric assumptions. -/
theorem absoluteRR_down_of_cech_global_mumford
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (deligne discriminant : LineBundleSystem P)
    (F : StableFamily P.stable (𝓞 K))
    (I0 Pdl Dd : DetLattice K)
    (dict : MumfordDictionary P
      (mumfordDataOfDetCohomology P inp deligne discriminant) K I0 Pdl Dd)
    (h2 : MumfordTwoPrimary I0 Pdl Dd)
    (hodd : OddMumfordDatum I0 Pdl Dd)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hCech : detComplexClass (inp.cech F) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve)
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta)
    (n : ℕ) :
    ((unitLine C.toProjectiveFlatRelativeCurve).downIter C.toProjectiveFlatRelativeCurve E n).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
        (selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
          (omegaLine C).norm C.toProjectiveFlatRelativeCurve E ^ n) ^ 6 :=
  absoluteRR_down_of_mumford C E kappa delta
    (curve_normalization_of_cech_global_mumford C P inp deligne discriminant F
      I0 Pdl Dd dict h2 hodd kappa delta hCech hDeligne hDiscriminant) n

end ArithCoh.DRR.MumfordCechBridge
