import ActualOriginalCompatibleABCDomain
import Iut.Concrete.Existence

/-!
# Matching restricted existence from the ACTUAL elliptic-curve construction

This follows the actual choice in CurveInputs.concreteThetaDataExistence:
D is EllipticCurveData.thetaData with its actual admissible prime/Tate family,
actual anabelian existence and core. Its carried scalar map is canonical by
rfl. That witness travels INSIDE the predicate-P existence used by Corollary23.
No stronger compatible-existence hypothesis is postulated.

The generic ordinary providers below are the unchanged inputs of the original
curve construction. The actual tripod module replaces them by its existing
closed local/tower constructions and uses the genuine anabelian specialization.
This is a consumer-domain repair, not a proof of the variant or literal3.12.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalCompatibleABCExistence
open Iut NumberField WeierstrassCurve OrbicurveDataSection
open ActualOriginalBadPlaceCompatibility ActualOriginalCompatibleABCDomain
variable {T : Genl.HeightTheory}
variable {AG : AnabelianGeometry.{u}} {TG : TemperedGeometry AG}

/-- The EXISTING thetaData constructor supplies exactly the ordinary scalar
condition, independently of its geometric choices. -/
theorem constructor_compatible
    (C : EllipticCurveData.{u}) (CA : C.CurveArithmetic) (TI : C.TateInputs)
    {ell : ℕ} (hell : ell.Prime) (h7 : 7 ≤ ell) (R : C.ModEllRepData ell)
    (hsl : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod ell), A.toGL ∈ R.rep.range)
    (hP2 : ∀ w (hw : w ∈ C.badAll), ¬ ell ∣ TI.qOrder w hw)
    (hP5 : ∃ w ∈ C.badAll, residueChar w ≠ 2 ∧ residueChar w ≠ ell)
    (anab : AnabelianExistence AG TG) (hcore : HasCoreUniversally AG C.F C.E) :
    ScalarMapCompatibility (C.thetaData CA TI hell h7 R hsl hP2 hP5 anab hcore) := by
  rfl

/-- Matching predicate-P existence is DERIVED using the same actual thetaData
choice and its rfl scalar compatibility; no new existence premise. -/
theorem compatibleThetaDataExistence {K : T.CBS} {d : ℕ}
    (CI : CurveInputs.{u} T AG K d) (anab : AnabelianExistence AG TG)
    (LTp : ∀ D : InitialThetaData AG TG, LocalTheory.{u,v} D.Kt)
    (TLp : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt), ThetaLocalData D LT)
    (TAp : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt)
      (TL : ThetaLocalData D LT), TowerArithmetic D LT TL) :
    ThetaDataExistence (IsCompatibleConcrete.{u,v} (AG := AG) (TG := TG))
      CI.toCorollary22Inputs := by
  classical
  constructor
  intro x hx hxe ell hell h7 hP2 hP3 hP5 hsl
  have hcore : HasCoreUniversally AG (CI.curve x hx).F (CI.curve x hx).E := by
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
    (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5' anab hcore
  let LT := LTp D
  let TL := TLp D LT
  let QI : QPilotInputs D := (CI.curve x hx).qPilotInputs (CI.arith x hx) (CI.tate x hx)
    hell h7 (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5' anab hcore
  have hcompat : ScalarMapCompatibility D := by rfl
  let TA := TAp D LT TL
  refine ⟨concreteVariantData.{u,v} D LT TL QI,TL.invariants QI,
    ⟨D,LT,TL,QI,hcompat,rfl⟩,TA.certificate (show 7 ≤ D.ℓ from h7),
    ⟨TA.localEstimate⟩,rfl,CI.dmod_le x hx,?_,CI.logDiff_eq x hx,
    CI.logCond_ge x hx ell hell h7,CI.logCond_le x hx ell hell h7⟩
  exact (CI.curve x hx).logQ_eq (CI.arith x hx) (CI.tate x hx) hell h7
    (CI.modRep x hx ell hell) (hsl hx hell) hP2' hP5' anab hcore LT TL


/-- Restricted generic curve adapter with the matching existence DERIVED
above. It assumes ordinary source providers, not a new stronger existence. -/
theorem compatibleVariant_implies_abc_curves (A : T.ProofPackage)
    (CI : ∀ (K : T.CBS) (d : ℕ), CurveInputs.{u} T AG K d)
    (anab : AnabelianExistence AG TG)
    (LTp : ∀ D : InitialThetaData AG TG, LocalTheory.{u,v} D.Kt)
    (TLp : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt), ThetaLocalData D LT)
    (TAp : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt)
      (TL : ThetaLocalData D LT), TowerArithmetic D LT TL)
    (cheb : ChebyshevBound) (pnt : PrimeCountingBound)
    (h312 : ∀ (D : InitialThetaData AG TG) (LT : LocalTheory.{u,v} D.Kt)
      (TL : ThetaLocalData D LT) (QI : QPilotInputs D), ScalarMapCompatibility D →
      Corollary312Variant (concreteVariantData.{u,v} D LT TL QI)) : ABC T :=
  compatibleVariant_implies_abc A (fun K d => (CI K d).toCorollary22Inputs)
    (fun K d => compatibleThetaDataExistence (CI K d) anab LTp TLp TAp) cheb pnt h312

end Iut.SourceFaithful.ActualOriginalCompatibleABCExistence

-- Fresh scoped named-declaration audit (pending compiler queue).
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCExistence.constructor_compatible
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCExistence.compatibleThetaDataExistence
#print axioms Iut.SourceFaithful.ActualOriginalCompatibleABCExistence.compatibleVariant_implies_abc_curves
