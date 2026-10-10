module

public import RequestProject.DRR.MumfordCechBridge

/-!
# Explicit quasi-isomorphism input for the arithmetic Mumford Hodge class

The earlier Čech bridge records equality of the moduli Čech determinant
with the actual curve determinant as an explicit class-level input.
This leaf replaces the first part of that input by the EXISTING theorem
`Moduli.detComplexClass_of_qiso` applied to concrete, bundled two-term
chain-comparison data.

The remaining `hModel` is the comparison of the identified *target*
finite model with the independently constructed arithmetic-curve
`curveLambda`; it should be supplied by the S4/S6 geometric model
comparison. Crucially, this lemma does not fabricate a quasi-isomorphism
or assume a Mumford class relation.

No canonical line-map naturality, integral lattice scalar, archimedean
metric or global Mumford powered comparison is proved here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordTwoTorsion
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Moduli
open ArithCoh.Moduli.MumfordGlue

namespace ArithCoh.DRR.MumfordCechQuasiIsoBridge

/-- The actual source Čech determinant and any finite model connected
to it by a proved two-term quasi-isomorphism have equal Picard classes.
This is an application of the already checked geometric DET1 theorem. -/
theorem hodge_class_of_cech_quasi_iso
    {K : Type} [Field K] [NumberField K]
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (F : StableFamily P.stable (𝓞 K))
    (M : TwoTermComplex.{0} (𝓞 K))
    (hqiso : (inp.cech F).qisoData M) :
    (hodgeSystem P inp).bundle F = detComplexClass M := by
  exact (hodgeSystem_bundle_dedekind P inp F).trans
    (detComplexClass_of_qiso hqiso)

/-- Once the target two-term complex is identified with the original
arithmetic `curveLambda`, the moduli Hodge class has the genuine
arithmetic value. The quasi-isomorphism to this target is *proved data*,
not inferred from numerical equality of determinants. -/
theorem curve_hodge_of_cech_quasi_iso
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (P : ModuliProblem.{0}) (inp : DetCohomologyInput P)
    (F : StableFamily P.stable (𝓞 K))
    (M : TwoTermComplex.{0} (𝓞 K))
    (hqiso : (inp.cech F).qisoData M)
    (hModel : detComplexClass M =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve) :
    (hodgeSystem P inp).bundle F =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve :=
  (hodge_class_of_cech_quasi_iso P inp F M hqiso).trans hModel

/-- The actual absolute Mumford normalization follows from:
(1) the moduli Mumford comparison with its still-visible geometric
powered/odd inputs; (2) a genuine two-term Čech quasi-isomorphism;
(3) identification of the target model with the curve determinant;
(4) the independent Deligne and discriminant class identifications. -/
theorem curve_normalization_of_cech_quasi_iso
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
    (M : TwoTermComplex.{0} (𝓞 K))
    (hqiso : (inp.cech F).qisoData M)
    (hModel : detComplexClass M =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve)
    (hDeligne : deligne.bundle F = kappa)
    (hDiscriminant : discriminant.bundle F = delta) :
    (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta :=
  MumfordCechBridge.curve_normalization_of_cech_global_mumford
    C P inp deligne discriminant F I0 Pdl Dd dict h2 hodd kappa delta
    ((detComplexClass_of_qiso hqiso).trans hModel)
    hDeligne hDiscriminant

end ArithCoh.DRR.MumfordCechQuasiIsoBridge
