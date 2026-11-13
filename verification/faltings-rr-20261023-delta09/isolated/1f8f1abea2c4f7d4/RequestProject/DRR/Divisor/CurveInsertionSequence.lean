import RequestProject.DRR.InsertionMaps.ProjectiveCechExactGeometric
import RequestProject.DRR.InsertionMaps.ExtensionSequence
import RequestProject.DRR.Divisor.CurveInsertionGeometricSupport
import RequestProject.SerreLambda.CommonCechSourceMap

/-!
# The actual geometric insertion supplies the nonacyclic ambient sequence

A projective flat arithmetic curve, a line bundle and a finite-flat Cartier
divisor produce an actual degreewise exact sequence of their unchanged
ambient Čech smart truncations. Kernel H² vanishing is proved from the curve;
quotient H¹ vanishes from finite support. Quotient H⁰ finiteness and integral
projectivity are proved from finite-flat support. Neither kernel nor middle
H¹ is assumed to vanish.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.PNSerre
  ArithCoh.ClosedImmersion ArithCoh.Projective ArithCoh.PNCoh
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionSheafSequence"

/-- The original geometric insertion sequence in the fixed ambient projective space. -/
def curveInsertionSheafSequence : ShortComplex (space (𝓞 K) C.dimension).Modules :=
  (insertionSequence E.ι N).map (Scheme.Modules.pushforward C.embedding)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionSheafSequence_shortExact"

include hN in
/-- Both the geometric sequence and its original ambient direct image are exact. -/
theorem curveInsertionSheafSequence_shortExact : (curveInsertionSheafSequence C E N).ShortExact := by
  haveI := C.closed
  exact closedImmersion_pushforward_shortExact C.embedding _
    (insertionSequence_shortExact E.ι N hN)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotient_isQuasicoherent"

include hN in
/-- The actual supported quotient is quasicoherent after ambient pushforward.
The proof uses a line-bundle atlas on the finite divisor and the genuine
composition isomorphism of the two closed-immersion direct images. -/
theorem curveInsertionQuotient_isQuasicoherent :
    ((curveInsertionSheafSequence C E N).X₃).IsQuasicoherent := by
  haveI := C.closed
  haveI : E.D.IsSeparated := inferInstance
  haveI : CompactSpace E.D := inferInstance
  let L := (Scheme.Modules.pullback E.ι).obj N
  obtain ⟨𝔘,⟨A⟩⟩ := exists_finiteAffineAtlas L
    (localFrames_of_locallyRankOne L (pullback_locallyRankOne E.ι N hN))
  haveI := projective_pushforward_isQuasicoherent (E.ι ≫ C.embedding) L A
  let e := (Scheme.Modules.pushforwardComp E.ι C.embedding).app L
  exact (SheafOfModules.isQuasicoherent (space (𝓞 K) C.dimension).ringCatSheaf).prop_of_iso
    e.symm inferInstance

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionExact"

/-- A genuine exact sequence of the original ambient smart truncations.
The exact cycle row is produced using actual geometric H² vanishing. -/
def curveInsertionExact : ExactTwoTerm
    (commonCechTruncation C (twistDown E.ι N)) (commonCechTruncation C N)
    (commonCechTruncation C (restrictQuot E.ι N)) := by
  have hL := locallyRankOne_twistDown E.ι N E.cartier hN
  haveI : ((curveInsertionSheafSequence C E N).X₁).IsQuasicoherent := by
    change ((Scheme.Modules.pushforward C.embedding).obj (twistDown E.ι N)).IsQuasicoherent
    exact arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C _
      (localFrames_of_locallyRankOne _ hL)
  haveI := arithmetic_HR_subsingleton C _ hL 2 (by decide)
  haveI : Subsingleton (HR (pnBase (𝓞 K) C.dimension)
      (curveInsertionSheafSequence C E N).X₁ 2) := by
    change Subsingleton (HR (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj (twistDown E.ι N)) 2)
    exact (arithmeticCurve_sheafH_linearEquiv C _ 2).toEquiv.subsingleton
  exact ProjectiveCech.smartExact (curveInsertionSheafSequence C E N)
    (curveInsertionSheafSequence_shortExact C E N hN)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionExact_injection"

/-- The kernel map is the actual S6 source map of the geometric insertion. -/
theorem curveInsertionExact_injection :
    ExtensionModel.ambientInjection (curveInsertionExact C E N hN) =
      commonCechTruncationMap C (insertionSequence E.ι N).f := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionExact_projection"

/-- The quotient map is the actual S6 source map of the geometric restriction. -/
theorem curveInsertionExact_projection :
    ExtensionModel.ambientProjection (curveInsertionExact C E N hN) =
      commonCechTruncationMap C (insertionSequence E.ι N).g := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientH0"

/-- The actual quotient cycles are geometric H⁰ on the finite divisor. -/
def curveInsertionQuotientH0 :
    TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)) ≃ₗ[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0 :=
  (commonCechTruncationH0 C (restrictQuot E.ι N)).trans
    (restrictQuot_linearEquiv E.ι C.f N 0)

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientH0_projective"

include hN in
/-- Quotient cycle projectivity is geometric and integral. -/
theorem curveInsertionQuotientH0_projective : Module.Projective (𝓞 K)
    (TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) := by
  haveI := curveAcyclicQuotient_projective C E N hN
  exact Module.Projective.of_equiv (curveInsertionQuotientH0 C E N).symm

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientH0_finite"

include hN in
/-- Finiteness of the actual quotient cycles is supplied by geometric insertion. -/
theorem curveInsertionQuotientH0_finite : Module.Finite (𝓞 K)
    (TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact Module.Finite.equiv (curveInsertionQuotientH0 C E N).symm

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionQuotientH1_subsingleton"

include hN in
/-- The entire integral quotient H¹ vanishes, by affine finite support and
actual Čech-to-sheaf cohomology comparison. -/
theorem curveInsertionQuotientH1_subsingleton :
    Subsingleton (TwoTermH1 (commonCechTruncation C (restrictQuot E.ι N))) := by
  haveI := curveInsertionQuotient_isQuasicoherent C E N hN
  haveI := E.restrictQuot_H_subsingleton N hN 1 (by decide)
  let F := (curveInsertionSheafSequence C E N).X₃
  haveI : Subsingleton (RH (baseAction (pnBase (𝓞 K) C.dimension) F) 1
      ((pnSys (𝓞 K) C.dimension).O ∅)) := by
    change Subsingleton (HR (pnBase (𝓞 K) C.dimension) F 1)
    exact (arithmeticCurve_sheafH_linearEquiv C (restrictQuot E.ι N) 1).toEquiv.subsingleton
  exact (baseCechCohomologyEquiv (baseAction (pnBase (𝓞 K) C.dimension) F)
    (ArithCoh.PNCoh.pnSys (𝓞 K) C.dimension) ArithCoh.PNCoh.pnSys_cov
    (ArithCoh.ProjectiveFiniteness.projective_acyclic F) 0).toEquiv.subsingleton

#eval IO.eprintln "HORIZONTAL_ROW before curveInsertionMiddleModel"

/-- The actual geometry produces a compatible finite middle model with
nonzero kernel/middle H¹ retained. -/
def curveInsertionMiddleModel
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N))) :
    FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N) := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.middleModel (curveInsertionExact C E N hN) M

end ArithCoh.DRR.Divisor


#eval IO.eprintln "HORIZONTAL_ROW module complete RequestProject.DRR.Divisor.CurveInsertionSequence"
#print axioms ArithCoh.DRR.Divisor.curveInsertionSheafSequence
#print axioms ArithCoh.DRR.Divisor.curveInsertionSheafSequence_shortExact
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotient_isQuasicoherent
#print axioms ArithCoh.DRR.Divisor.curveInsertionExact
#print axioms ArithCoh.DRR.Divisor.curveInsertionExact_injection
#print axioms ArithCoh.DRR.Divisor.curveInsertionExact_projection
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientH0
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientH0_projective
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientH0_finite
#print axioms ArithCoh.DRR.Divisor.curveInsertionQuotientH1_subsingleton
#print axioms ArithCoh.DRR.Divisor.curveInsertionMiddleModel
