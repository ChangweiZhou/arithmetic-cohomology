import ActualInitialThetaInd1Procession
import ActualInitialThetaInd1Packet

/-!
# Original full procession Ind1 ACTUALLY applies to the original Theta packet

This is the binding of III3.11(i)(Ind1) to the initial Theta datum D.
The category class and ENTIRE native realization fiber used in each
(label,place)factor come from the actual full original procession, with
the true source residue prime equality proved from its original V section.
No independent fresh packet automorphism is substituted for the procession.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaInd1Binding

open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualNonarchPrimeStrip
open ActualInitialThetaInd1Procession ActualInitialThetaInd1Packet

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (nativeLog : ∀ p : Nat.Primes, NativeLogarithm p)

/-- The original procession includes the zero-stage and every Gaussian j-stage. -/
def stage (i : GaussianLabel D) : Fin (((D.ℓ - 1) / 2) + 1) :=
  ⟨i.val+1,by omega⟩

/-- The original section's local residue prime is EXACTLY this source packet prime. -/
theorem prime_eq_packet (p : Nat.Primes) (w : ModFiber D p) : prime D w.val = p :=
  Subtype.ext ((prime_eq_base D w.val).trans w.property)

/-- Transport a genuine actual local lift along equality of its ORIGINAL rational residue prime. -/
def atPrime (E : Choices D nativeLog (((D.ℓ - 1) / 2) + 1))
    (k : Fin (((D.ℓ - 1) / 2) + 1)) (j : Fin (k.val+1)) (w : Index D)
    (p : Nat.Primes) (hp : prime D w = p) :
    letI : Fact (IsOver D.Kt p (.finite (D.V.sectFin w))) :=
      ⟨(isOver_finite_iff p _).mpr (congrArg Subtype.val hp)⟩
    ActualSourceInd1TensorAction.FactorChoice p (nativeLog p) (.finite (D.V.sectFin w)) := by
  subst p
  exact ⟨E.1.arithmetic k j w,E.2.component k j w⟩

/-- Extract the actual original full procession choice, retaining its precise category class. -/
def packetChoice (E : Choices D nativeLog (((D.ℓ - 1) / 2) + 1))
    (p : Nat.Primes) (i : GaussianLabel D) :
    Choice D p (nativeLog p) i where
  permutation := E.1.index (stage D i)
  component a w := atPrime D nativeLog E (stage D i) a w.val p (prime_eq_packet D p w)

/-- The genuine full original procession action on its actual whole completion tensor packet. -/
def action (E : Choices D nativeLog (((D.ℓ - 1) / 2) + 1))
    (p : Nat.Primes) (i : GaussianLabel D) : Packet D p i ≃ₗ[ℚ_[p]] Packet D p i :=
  ActualInitialThetaInd1Packet.action D p (nativeLog p) i (packetChoice D nativeLog E p i)

/-- The original categorical Ind1 action preserves its literal native source tensor shell. -/
theorem action_shell (E : Choices D nativeLog (((D.ℓ - 1) / 2) + 1))
    (p : Nat.Primes) (i : GaussianLabel D) :
    action D nativeLog E p i '' shell D p (nativeLog p) i ⊆ shell D p (nativeLog p) i :=
  ActualInitialThetaInd1Packet.action_shell D p (nativeLog p) i (packetChoice D nativeLog E p i)

end Iut.SourceFaithful.ActualInitialThetaInd1Binding

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.stage
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.prime_eq_packet
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.atPrime
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.packetChoice
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.action
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Binding.action_shell
