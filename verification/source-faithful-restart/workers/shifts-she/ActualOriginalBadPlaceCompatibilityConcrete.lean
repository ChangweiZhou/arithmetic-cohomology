import ActualOriginalBadPlaceCompatibility
import Iut.Concrete.Existence
import ActualHolomorphicPrimeStrip

/-!
# Compatibility on the genuine original arithmetic theta-data construction

This applies to the EXISTING EllipticCurveData.thetaData constructor, using the
actual genuine anabelian/tempered theories and the original arithmetic inputs.
Its carried algebra is the actual canonical subtype algebra by construction.
No model/provider is substituted and no extra badness premise is installed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalBadPlaceCompatibilityConcrete
open Iut NumberField WeierstrassCurve OrbicurveDataSection Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualOriginalBadPlaceCompatibility

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (C : EllipticCurveData.{u}) (CA : C.CurveArithmetic) (TI : C.TateInputs) {ell : ℕ}
variable (hell : ell.Prime) (h7 : 7 ≤ ell) (R : C.ModEllRepData ell)
variable (hsl : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod ell), A.toGL ∈ R.rep.range)
variable (hP2 : ∀ w (hw : w ∈ C.badAll), ¬ ell ∣ TI.qOrder w hw)
variable (hP5 : ∃ w ∈ C.badAll, residueChar w ≠ 2 ∧ residueChar w ≠ ell)
variable (anab : AnabelianExistence (genuineAG h27) (genuineTG h27))
variable (hcore : HasCoreUniversally (genuineAG h27) C.F C.E)

/-- The EXISTING original arithmetic constructor, with actual genuine theories. -/
abbrev sourceData := C.thetaData CA TI hell h7 R hsl hP2 hP5 anab hcore

/-- The actual original constructor already uses the correct scalar embedding. -/
theorem source_compatible : ScalarMapCompatibility
    (sourceData h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore) := by
  rfl

/-- Thus its actual carried scalar action satisfies the correctly pinned tower as well. -/
theorem source_exactTower : ExactCarriedTower
    (sourceData h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore) :=
  exactTower_of_compatible _ (source_compatible h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore)

/-- On the actual source constructor, hw PROVES hb; no independent badness hypothesis. -/
theorem source_selected_isBad (w : FinitePlace ↥(fieldOfModuli C.F C.E))
    (hw : w ∈ C.VBadOf ell) :
    IsBadK (sourceData h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore)
      ((sourceData h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore).V.sectFin w) :=
  selected_isBad _ (source_compatible h27 C CA TI hell h7 R hsl hP2 hP5 anab hcore) w hw

end Iut.SourceFaithful.ActualOriginalBadPlaceCompatibilityConcrete
