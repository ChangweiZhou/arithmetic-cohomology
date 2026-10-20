import Iut.Anabelian.Genuine.Theory
noncomputable section
set_option Elab.async false
open scoped Classical
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverOverlaySpecialization
open Iut.Anabelian
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic]
variable (n : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

/-- Same public source statement, now using its representative computation theorem. -/
theorem source_mk (s : Genuine.Hgp E n M pm) :
    Genuine.pi1EquivC E n M pm (QuotientGroup.mk s) = QuotientGroup.mk s :=
  Genuine.pi1EquivC_mk E n M pm s

/-- Same actual quotient groups; equality to the original canonical transport is proved. -/
theorem source_eq_canonical :
    Genuine.pi1EquivC E n M pm = GaloisPi1.canonicalEquivOfSetEq
      (Genuine.isClosed_Hgp E n M pm) (Genuine.SgenC_of_charZero E n M) :=
  Genuine.pi1EquivC_eq_canonical E n M pm

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverOverlaySpecialization
