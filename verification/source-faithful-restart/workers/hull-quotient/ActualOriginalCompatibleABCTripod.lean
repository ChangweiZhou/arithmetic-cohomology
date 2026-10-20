import ActualOriginalCompatibleABCExistence
import Iut.Tripod.ClassicalAbcOfVariant
import Iut.Anabelian.GenuineEtale

/-!
# The actual tripod existence/application on the corrected scalar domain

The proof keeps the SAME actual Legendre curve, thetaData choice, two-torsion,
concreteLocalTheory, thetaLocalData and towerArithmetic_of_towerLocalHyp used
by Iut.Tripod.concreteThetaDataExistence'. The rfl scalar witness is retained
through the actual predicate-P existence proof. There is NO assumption of a
stronger existence statement, toy provider, or variant for arbitrary D.

The genuine headline specializes the SAME construction to genuinePi1Theory /
temperedTheory; its ONLY variant premise is on ScalarMapCompatibility data.
CanLift27 remains the existing exact earlier geometric premise. This is only
a corrected conditional ABC CONSUMER, not literal3.12->variant or E1/E2.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iut.SourceFaithful.ActualOriginalCompatibleABCTripod
open Iut NumberField Iut.EllipticCurveData Iut.Anabelian Iut.LocalConstruct
open Iut.Tripod
open ActualOriginalBadPlaceCompatibility ActualOriginalCompatibleABCDomain
open scoped Classical
variable (Pi1 : EtalePi1Theory.{0}) (Tp : TemperedPi1Theory Pi1)

/-- Actual closed-provider tripod existence, now producing the EXACT restricted
predicate. Its original thetaData constructor is preserved, with rfl compatibility. -/
theorem compatibleThetaDataExistence' {K : CompactlyBounded} {d : ℕ} {TK : ℝ}
    (CF : CurveFactsProp tripodProviders K d TK) (hN : NorthcottHyp) :
    ThetaDataExistence (IsCompatibleConcrete.{0,0}
      (AG := modelAG Pi1) (TG := modelTG Pi1 Tp))
      (curveInputs tripodProviders K d CF (coreFiniteness Pi1 _ K d) hN
        torsionDegreeBound_three' torsionDegreeBound_five'
        (legendreHeight _ K) (twoAdicBound _ K) (logCondGe _) (logCondLe _)).toCorollary22Inputs := by
  set CI := curveInputs tripodProviders K d CF (coreFiniteness Pi1 _ K d) hN
    torsionDegreeBound_three' torsionDegreeBound_five'
    (legendreHeight _ K) (twoAdicBound _ K) (logCondGe _) (logCondLe _) with hCI
  constructor
  intro x hx hxe ell hell h7 hP2 hP3 hP5 hsl
  have hcore : OrbicurveDataSection.HasCoreUniversally (modelAG Pi1)
      (CI.curve x hx).F (CI.curve x hx).E := by
    by_contra h
    exact hxe ⟨hx,h⟩
  have hP2' : ∀ w (hw : w ∈ (CI.curve x hx).badAll),
      ¬ ell ∣ (CI.tate x hx).qOrder w hw := by
    intro w hw
    have h := hP2 w ((CI.arith x hx).badAll_finite.mem_toFinset.mpr hw)
    change ¬ ell ∣ (if h : w ∈ (CI.curve x hx).badAll then
      (CI.tate x hx).qOrder w h else 0) at h
    rwa [dif_pos hw] at h
  have hP5' : ∃ w ∈ (CI.curve x hx).badAll, residueChar w ≠ 2 ∧ residueChar w ≠ ell := by
    obtain ⟨w,hw,h⟩ := hP5
    exact ⟨w,(CI.arith x hx).badAll_finite.mem_toFinset.mp hw,h⟩
  let D := (CI.curve x hx).thetaData (CI.arith x hx) (CI.tate x hx) hell h7
    (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5' (anabelianExistence Pi1 Tp) hcore
  have htwo : TwoTorsionRational D :=
    two_torsion_curveOf x (tripodProviders.torsionFinite3 x.1)
      (tripodProviders.torsionFinite5 x.1)
  let QI : QPilotInputs D := (CI.curve x hx).qPilotInputs (CI.arith x hx) (CI.tate x hx)
    hell h7 (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5'
    (anabelianExistence Pi1 Tp) hcore
  let LT := concreteLocalTheory D.Kt
  let TL := thetaLocalData D LT htwo QI
  let TA : TowerArithmetic D LT TL :=
    towerArithmetic_of_towerLocalHyp tripodProviders x hell h7 (hsl hx hell) hP2' hP5'
      (anabelianExistence Pi1 Tp) hcore (towerLocalHyp _)
      torsionDegreeBound_three' torsionDegreeBound_five' LT htwo
  have hcompat : ScalarMapCompatibility D := by rfl
  refine ⟨concreteVariantData.{0,0} D LT TL QI,TL.invariants QI,
    ⟨D,LT,TL,QI,hcompat,rfl⟩,TA.certificate (show 7 ≤ D.ℓ from h7),
    ⟨TA.localEstimate⟩,rfl,CI.dmod_le x hx,?_,CI.logDiff_eq x hx,
    CI.logCond_ge x hx ell hell h7,CI.logCond_le x hx ell hell h7⟩
  exact (CI.curve x hx).logQ_eq (CI.arith x hx) (CI.tate x hx) hell h7
    (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5'
    (anabelianExistence Pi1 Tp) hcore LT TL

/-- The actual bounded-height ABC reduction requires the variant ONLY on
scalar-compatible data, and uses the PROVED matching existence just above. -/
theorem abc_of_compatible_variant
    (h312 : ∀ (D : InitialThetaData (modelAG Pi1) (modelTG Pi1 Tp))
      (LT : LocalTheory.{0,0} D.Kt) (TL : ThetaLocalData D LT) (QI : QPilotInputs D),
      ScalarMapCompatibility D →
      Corollary312Variant (concreteVariantData.{0,0} D LT TL QI)) :
    tripodTheory.StatementII := by
  let CF : ∀ K d, CurveFactsProp tripodProviders K d (cyclicConst K) :=
    fun K d => ⟨cyclicBoundOdd _ K d⟩
  exact statementII_of_cor312
    (fun K d => (curveInputs tripodProviders K d (CF K d) (coreFiniteness Pi1 _ K d)
      northcottHyp torsionDegreeBound_three' torsionDegreeBound_five'
      (legendreHeight _ K) (twoAdicBound _ K) (logCondGe _)
      (logCondLe _)).toCorollary22Inputs)
    (fun K d => compatibleThetaDataExistence' Pi1 Tp (CF K d) northcottHyp)
    chebyshevBoundExplicit primeCountingBoundExplicit
    (fun _ ⟨D,LT,TL,QI,hcompat,hX⟩ => hX ▸ h312 D LT TL QI hcompat)

/-- Restricted variant -> classical ABC, with the existing II->I passage.
No unrestricted-D variant theorem is invoked anywhere in this adapter. -/
theorem classicalABC_of_compatible_variant
    (h312 : ∀ (D : InitialThetaData (modelAG Pi1) (modelTG Pi1 Tp))
      (LT : LocalTheory.{0,0} D.Kt) (TL : ThetaLocalData D LT) (QI : QPilotInputs D),
      ScalarMapCompatibility D →
      Corollary312Variant (concreteVariantData.{0,0} D LT TL QI)) : ClassicalABC :=
  classicalABC_of_statementI (statementI_of_statementII (abc_of_compatible_variant Pi1 Tp h312))

/-- The actual GENUINE anabelian/tempered route, with the corrected variant
DOMAIN. The variant itself remains a hypothesis, not a theorem of this file. -/
theorem classicalABC_of_compatible_variant_genuine (h27 : AffOrbicurve.CanLift27.{0})
    (h312 : ∀ (D : InitialThetaData (modelAG (genuinePi1Theory h27))
        (modelTG (genuinePi1Theory h27) (temperedTheory (genuineEtaleData h27))))
      (LT : LocalTheory.{0,0} D.Kt) (TL : ThetaLocalData D LT) (QI : QPilotInputs D),
      ScalarMapCompatibility D →
      Corollary312Variant (concreteVariantData.{0,0} D LT TL QI)) : ClassicalABC :=
  classicalABC_of_compatible_variant (genuinePi1Theory h27)
    (temperedTheory (genuineEtaleData h27)) h312

end Iut.SourceFaithful.ActualOriginalCompatibleABCTripod

-- Fresh scoped named-declaration audit (pending compiler queue).
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCTripod.compatibleThetaDataExistence'
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCTripod.abc_of_compatible_variant
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCTripod.classicalABC_of_compatible_variant
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCTripod.classicalABC_of_compatible_variant_genuine
