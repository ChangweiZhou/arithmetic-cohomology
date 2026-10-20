import ActualOriginalThetaConstantCoverQuotientTransport
import Iut.Anabelian.Genuine.Theory

/-! The unchanged OLD public pi1EquivC is tested against the newly proved
actual identity quotient transport. No production declaration is modified. -/
noncomputable section
set_option Elab.async false
attribute [local instance low] Classical.propDecidable
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaConstantCoverOldSpecialization
open Iut.Anabelian
open ActualOriginalThetaConstantCoverQuotientTransport
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic]
variable (n : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile
  "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-old-specialization-stage.json"
  "{\"stage\":\"imports_ready\",\"async\":false}")

/-- Exact computation of the UNCHANGED original public source equivalence. -/
theorem old_pi1EquivC_mk (s : Genuine.Hgp E n M pm) :
    Genuine.pi1EquivC E n M pm (QuotientGroup.mk s) = QuotientGroup.mk s := by
  change canonicalEquiv (Genuine.isClosed_Hgp E n M pm)
    (Genuine.SgenC_of_charZero E n M) (QuotientGroup.mk s) = QuotientGroup.mk s
  exact canonicalEquiv_mk _ _ s

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile
  "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-old-specialization-stage.json"
  "{\"stage\":\"old_pi1EquivC_mk_checked_command\",\"async\":false}")

/-- Pointwise comparison with the explicit SAME-H quotient maps. -/
theorem old_pi1EquivC_eq_identityEquiv :
    Genuine.pi1EquivC E n M pm = identityEquiv (Genuine.isClosed_Hgp E n M pm)
      (Genuine.SgenC_of_charZero E n M) := by
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
  rw [old_pi1EquivC_mk, identityEquiv_mk]

run_cmd Lean.Elab.Command.liftIO (IO.FS.writeFile
  "/Users/pencilbard/Documents/ChatGPT/Mochizuki project/verification/source-faithful-restart/workers/shifts-she/tmp/constant-cover-old-specialization-stage.json"
  "{\"stage\":\"old_eq_identity_checked_command\",\"async\":false}")

end Iut.SourceFaithful.ActualOriginalThetaConstantCoverOldSpecialization
