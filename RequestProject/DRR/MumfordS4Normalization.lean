module

public import RequestProject.DRR.MumfordS4Comparison
public import RequestProject.DRR.MumfordAbsoluteBridge
public import RequestProject.Moduli.DetCohomology

/-!
# Structure-sheaf absolute Mumford normalization from the actual S4 complex

The horizontal absolute DRR theorem requires the normalization

  lambda(O)^12 = kappa * delta   in Pic(𝓞 K).

We no longer assume the *Hodge-to-curve* class equality as an
unexplained standalone input. Instead:

1. Choose the existing, geometrically constructed S4 finite projective
   model of the **original structure sheaf** on the arithmetic curve.
2. Require an actual two-term chain quasi-isomorphism from the moduli
   stable family's Čech complex to that specific S4 model (not simply
   a presumed equality of determinant classes).
3. Isolate the exact fraction-field convention change: the moduli
   determinant uses FractionRing(𝓞 K), while the S4 curveLambda uses K.
4. Use the already-proved S4 model-to-original-sheaf H⁰/H¹ comparison
   (no geometry assumed at this step).
5. Supply the existing moduli-to-lattice dictionary, global Mumford
   powered/odd data, and separate Deligne/discriminant identifications.

The mathematical obligations in (2), (3) and (5) remain explicit.
The resulting theorem is class-level, not a canonical global
Mumford isomorphism or Quillen isometry.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.SerreLambda
open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordTwoTorsion

namespace ArithCoh.DRR.MumfordS4Normalization

/-- The actual chosen S4 finite model of the original curve's
structure sheaf. This is not a freestanding abstract determinant
lattice: it carries the original augmentation and quasi-isomorphism. -/
noncomputable def unitS4Model
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) :
    FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve
        (unitLine C.toProjectiveFlatRelativeCurve).sheaf) :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf
    (unitLine C.toProjectiveFlatRelativeCurve).rankOne

/-- The chosen **actual** S4 model's determinant, computed using K,
equals the geometric curve's structure-sheaf determinant class.
The equality follows from the H⁰/H¹ sheaf comparisons, not from
a Mumford or GAGA hypothesis. -/
theorem unitS4Model_class_eq_curveLambda
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) :
    ArithCoh.DRR.modelLambdaClass K (unitS4Model C) =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve := by
  exact MumfordS4Determinant.chosen_commonCech_modelLambda_eq_curveLambda
    C.toProjectiveFlatRelativeCurve
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf
    (unitLine C.toProjectiveFlatRelativeCurve).rankOne

/-- The geometric Hodge-class comparison, now obtained from a real
quasi-isomorphism and the explicitly isolated change of fraction
field. Neither the original stable-family Čech-to-S4 comparison nor
the number-field change is smuggled in as a Picard equality. -/
theorem unit_hodge_eq_curveLambda_of_S4
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (F : StableFamily P.stable (𝓞 K))
    (hqiso : (inp.cech F).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)))
    (hFraction :
      detComplexClass
          (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)) =
        ArithCoh.DRR.modelLambdaClass K (unitS4Model C)) :
    (hodgeSystem P inp).bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve := by
  calc
    (hodgeSystem P inp).bundle F = detComplexClass (inp.cech F) :=
      hodgeSystem_bundle_dedekind P inp F
    _ = detComplexClass
        (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)) :=
      detComplexClass_of_qiso hqiso
    _ = ArithCoh.DRR.modelLambdaClass K (unitS4Model C) := hFraction
    _ = (unitLine C.toProjectiveFlatRelativeCurve).lambda
          C.toProjectiveFlatRelativeCurve :=
      unitS4Model_class_eq_curveLambda C

/-- The class-level Mumford normalization and thus the absolute
horizontal DRR base case. Unlike earlier wrappers, `hHodge` is now
proved from the original S4 geometric comparison and genuine
two-term map data, not supplied directly. -/
theorem unit_absolute_mumford_normalization_of_S4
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
    (hqiso : (inp.cech F).qisoData
      (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)))
    (hFraction :
      detComplexClass
          (MumfordS4ModuliModel.ofFiniteProjectiveModel (unitS4Model C)) =
        ArithCoh.DRR.modelLambdaClass K (unitS4Model C))
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta := by
  have hHodge :
      (mumfordDataOfDetCohomology P inp deligne discriminant).hodge.bundle F =
        (unitLine C.toProjectiveFlatRelativeCurve).lambda
          C.toProjectiveFlatRelativeCurve :=
    unit_hodge_eq_curveLambda_of_S4 C P inp F hqiso hFraction
  exact MumfordAbsoluteBridge.curve_normalization_of_global_mumford
    C P (mumfordDataOfDetCohomology P inp deligne discriminant)
    F I0 Pdl Dd dict h2 hodd kappa delta
    hHodge hDeligne hDiscriminant

end ArithCoh.DRR.MumfordS4Normalization
