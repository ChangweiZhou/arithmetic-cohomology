import RequestProject.SerreLambda.CommonCechH0Naturality

/-! CHECKED application preparation for the original arithmetic RR endpoint.
This adds only the missing H¹ naturality statement for the existing
commonCechTruncationH1 and commonCechTruncationMap. The accepted H⁰ square,
common truncation, coefficient map and closed-immersion comparison are imported
unchanged, not replaced. Whole-source current342 and importing audit343 passed. No final RR claim is made. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
  ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.ClosedImmersion
  ArithCoh.CechSys ArithCoh.CechRes ArithCoh.ProjectiveFiniteness

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}

#eval IO.eprintln "COMMON_CECH_H1 before original naturality application"

/-- The original full cycle quotient comparison to curve H¹ commutes with
its actual coefficient map; no map is reconstructed from cohomology. -/
theorem commonCechTruncationH1_naturality (f : L ⟶ L')
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : TwoTermH1 (commonCechTruncation C L)) :
    commonCechTruncationH1 C L' hL' ((commonCechTruncationMap C f).H1map x) =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f) f 1
        (commonCechTruncationH1 C L hL x) := by
  refine Submodule.Quotient.induction_on
    (LinearMap.range (commonCechTruncation C L)) x (fun c => ?_)
  simp only [TwoTermHom.H1map_mk, commonCechTruncationH1,
    LinearEquiv.trans_apply, baseCechCohomologyEquiv_mk]
  have hclass := cechClass_map (O := pnSys (𝓞 K) C.dimension) (hcov := pnSys_cov)
    ((SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward C.embedding).map f))
    0 c.val.val c.val.property
    (baseCechCycles_closed
      (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension) c)
  have hcurve := arithmeticCurve_sheafH_linearEquiv_naturality C f 1
    (cechClass (pnSys (𝓞 K) C.dimension) pnSys_cov 0 c.val.val c.val.property
      (baseCechCycles_closed
        (baseAction (pnBase (𝓞 K) C.dimension)
          ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension) c))
  exact (congrArg (fun y => arithmeticCurve_sheafH_linearEquiv C L' 1 y) hclass).trans hcurve

end ArithCoh.SerreLambda

#print axioms ArithCoh.SerreLambda.commonCechTruncationH1_naturality
#check @ArithCoh.SerreLambda.commonCechTruncationH1_naturality
