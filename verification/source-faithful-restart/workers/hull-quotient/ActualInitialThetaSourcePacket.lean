import ActualSourceInd2Family
import ActualInitialThetaGaussianPilot

/-!
# Actual initial-Theta source packets and Gaussian coefficients

III Remark3.1.1(iii), Proposition3.2(ii), Proposition3.5(ii)(c), Theorem3.11(i).
This is the ORIGINAL initial datum's Fmod-place product and its actual
valuation-section lifts in K, with every source capsule label retained.
No freely specified fiber, degree, q-scalar, or IV owner container is used.
All root choices are shared by the actual place, and all Ism choices are
shared by(label,place), before passing to the tensor-summand product.

Scope: the actual fixed holomorphic arithmetic data (a) and Gaussian-value
portion of(b), before the full Kummer/Ind1/Ind3 reconstruction. The sets below
are explicit arithmetic subfamilies, NOT asserted to be the entire U of3.12.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaSourcePacket

open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualSourceInd2TensorAction ActualSourceInd2Family ActualSourceDeterminantWeights

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (p : Nat.Primes) (L : NativeLogarithm p)
variable (i : GaussianLabel D)

abbrev ModField := ↥(Iut.fieldOfModuli D.F D.E)
abbrev Label := ActualInitialThetaGaussianPilot.Capsule D i
abbrev ModFiber := BaseFiber (F := ModField D) p
abbrev SourceTuple := ActualSourceDeterminantWeights.PacketIndex
  (A := Label D i) (F := ModField D) p

/-- Exactly the initial datum's valuation section, in every actual capsule factor. -/
def chosen : Label D i → ModFiber D p → FinitePlace D.Kt :=
  fun _ w => D.V.sectFin w.val

instance chosenLiesOver (a : Label D i) (w : ModFiber D p) :
    Fact (FinitePlace.LiesOver (chosen D p i a w) w.val) :=
  ⟨D.V.sectFin_liesOver w.val⟩

/-- Original place tuple in the actual K-completion tensor product. -/
def places (t : SourceTuple D p i) : Label D i → Place D.Kt :=
  packetPlaces p (chosen D p i) t

instance placesOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (places D p i t a)) :=
  ⟨(isOver_finite_iff p _).mpr (chosen_residueChar p (chosen D p i) a (t a))⟩

/-- Original source packet, with one summand for EVERY source place tuple. -/
abbrev Packet := SourcePacket p (chosen D p i)

/-- Actual source monoanalytic integral structure, not an owner chosen container. -/
def shell : Set (Packet D p i) := sourceShell p L (chosen D p i)

/-- ALL source additive isometry choices, correlated by(label,place). -/
abbrev Isometries := SourceIsm p L (chosen D p i)

/-- Their genuine action on the original initial-Theta packet. -/
def action (e : Isometries D p L i) : Packet D p i ≃ₗ[ℚ_[p]] Packet D p i :=
  sourceAction p L (chosen D p i) e

/-- The actual original native source tensor shells are retained. -/
theorem action_shell (e : Isometries D p L i) :
    action D p L i e '' shell D p L i ⊆ shell D p L i :=
  sourceAction_shell p L (chosen D p i) e

variable (htwo : Iut.TwoTorsionRational D)

/-- Keep an actual normalized-root choice at EACH original valuation-section place. -/
abbrev RootChoices := ∀ w : ModFiber D p, rootFiber D htwo (D.V.sectFin w.val)

/-- The proved Tate-root construction witnesses nonemptiness, without collapsing the orbit. -/
def chosenRoots : RootChoices D p htwo :=
  fun w => ⟨qrootUnit D htwo _, qroot_mem_rootFiber D htwo _⟩

/-- Original Gaussian values in EVERY tensor summand, using the same place root. -/
def gaussianSection (r : RootChoices D p htwo) : Packet D p i :=
  fun t => gaussianValue D p i (places D p i t) ((r (t (distinguished D i))).val)

/-- The actual root and additive-isometry subfamily before Ind1/Ind3. -/
def rootInd2Images : Set (Packet D p i) :=
  {y | ∃ r : RootChoices D p htwo, ∃ e : Isometries D p L i,
    y = action D p L i e (gaussianSection D p i htwo r)}

/-- Each member comes from ORIGINAL Tate roots and the actual source-correlated action. -/
theorem rootInd2_mem (r : RootChoices D p htwo) (e : Isometries D p L i) :
    action D p L i e (gaussianSection D p i htwo r) ∈ rootInd2Images D p L i htwo :=
  ⟨r, e, rfl⟩

/-- The source normalization degrees come from THESE actual completion extensions. -/
def normalizationDegree (t : SourceTuple D p i) : ℕ :=
  sourceNv p (chosen D p i) t

/-- The same original source degrees determine the integer determinant powers. -/
def determinantWeight (t : SourceTuple D p i) : ℕ :=
  sourceWeight p (chosen D p i) t

/-- Exact N_v-weight clearing on the ORIGINAL initial-Theta tensor family. -/
theorem normalization_clears (t : SourceTuple D p i) :
    normalizationDegree D p i t * determinantWeight D p i t =
      sourceDenominator p (chosen D p i) :=
  sourceWeight_clears p (chosen D p i) t

end Iut.SourceFaithful.ActualInitialThetaSourcePacket

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.ModField
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.Label
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.ModFiber
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.SourceTuple
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.chosen
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.chosenLiesOver
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.places
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.placesOver
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.Packet
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.shell
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.Isometries
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.action
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.action_shell
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.RootChoices
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.chosenRoots
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.gaussianSection
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.rootInd2Images
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.rootInd2_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.normalizationDegree
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.determinantWeight
#print axioms Iut.SourceFaithful.ActualInitialThetaSourcePacket.normalization_clears
