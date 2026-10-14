import RequestProject.Parshin.KummerStrictLoss.ActualKummerPoint
import RequestProject.Parshin.KummerStrictLoss.ValuationTheorem
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.KummerStrictLoss.Contact
open Algebra Valuation Point
variable {F : Type*} [Field F] [CharZero F]
def coordinates (W : WeierstrassCurve F) : W.toAffine.Point → Option (F × F)
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x,y)
/-- The standard good-reduction coordinate formula, left undefined at O.
The identification with Neron local-height theory is an external input. -/
def goodCoefficient (val : AddValuation F (WithTop ℝ)) (P : (E (F:=F)).toAffine.Point) : Option ℝ :=
  (xCoordinate P).map (fun x => max 0 (-ord val x)/2)

theorem discriminant_unit (val : AddValuation F (WithTop ℝ))
    (h2 : ord val (2:F)=0) (h3 : ord val (3:F)=0) : ord val (E (F:=F)).Δ=0 := by
  rw [E_discriminant,neg_mul,ord_neg]
  exact Local.unit_monomial val h2 h3 6 6

namespace Actual
open CycleGeometry
local instance : DecidableEq Point.Actual.L := Classical.decEq _
theorem actual_R1_untwists_to_P :
    coordinates (E (F:=Point.Actual.L)) Point.Actual.P=
    (coordinates (FocusedSectionsDenominator.Sections.curve SourcePoints.z) SourcePoints.R1).map
      (fun xy => ((algebraMap SourceField.K Point.Actual.L) xy.1 /
          (algebraMap SourceField.K Point.Actual.L) SourceField.etaK,
        (algebraMap SourceField.K Point.Actual.L) xy.2 /
          ((algebraMap SourceField.K Point.Actual.L) SourceField.etaK*Point.Actual.κ))) := by
  have he : (algebraMap SourceField.K Point.Actual.L) SourceField.etaK=3*A Point.Actual.z := by
    calc
      _=(algebraMap SourceField.K Point.Actual.L) (FocusedSectionsDenominator.Sections.eta SourcePoints.z) :=
        congrArg (algebraMap SourceField.K Point.Actual.L) SourcePoints.eta_identification
      _=3*A Point.Actual.z := by
        simp [FocusedSectionsDenominator.Sections.eta,A,Point.Actual.z,map_ofNat]
  simp only [coordinates,Point.Actual.P,untwistedPoint,SourcePoints.R1,
    FocusedSectionsDenominator.Sections.R1,Option.map_some,Option.some.injEq]
  rw [he]
  apply Prod.ext
  · simp only [FocusedSectionsDenominator.Sections.x1,map_mul,map_neg,map_ofNat]
    change xP Point.Actual.z= -144*Point.Actual.z/(3*A Point.Actual.z)
    unfold xP
    field_simp [Point.Actual.A_ne]
    ring
  · simp [FocusedSectionsDenominator.Sections.y1,B,Point.Actual.k,Point.Actual.z,map_ofNat]

theorem actual_local_contact (val : AddValuation Point.Actual.L (WithTop ℝ))
    (h2 : ord val (2:Point.Actual.L)=0) (h3 : ord val (3:Point.Actual.L)=0) :
    goodCoefficient val ((2:ℕ) • Point.Actual.P)=
      some (|ord val Point.Actual.k|+(1/6)*max 0 (ord val (Point.Actual.k^4-432))) := by
  rw [goodCoefficient,Point.Actual.actual_source_double_coordinate,Option.map_some]
  congr 1
  exact Local.exact_local_contact val h2 h3 Point.Actual.z Point.Actual.k
    Point.Actual.z_ne Point.Actual.A_ne Point.Actual.B_ne Point.Actual.C_ne Point.Actual.source_relation
end Actual
end ArithCoh.Parshin.KummerStrictLoss.Contact
