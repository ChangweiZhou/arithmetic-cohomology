import SourceThetaDataCarrier
import ActualInitialThetaSourcePacket
import ActualOriginalThetaQEvaluationAnalytic

/-!
# Full native root/sign value profiles before additive Ind2

IUTII Corollary3.5(ii) retains the product of the
actual mu_(2ell) value sets across source cusp labels. The existing
rootInd2Images chooses one shared q root per place and is only an
arithmetic subfamily. Here every original Gaussian label has its OWN
native mu_(2ell) branch, still shared consistently at the same place
across tensor summands, and these branches enter BEFORE additive Ind2.
No commutation of additive Ind2 with field-unit multiplication is used.
Canonical eta evaluation and whole all-log/Ind3 provenance remain separate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
universe u
namespace Iut.SourceFaithful.ActualInitialThetaNativeValueProfile
open NumberField Iut.LocalConstruct Iut.Anabelian
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualSourceInd2TensorAction
variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D)

/-- Every actual native branch choice, independently by original label and place. -/
abbrev BranchChoices := ∀ _i : GaussianLabel D, ∀ w : ModFiber D p,
  rootsOfUnity (2*D.ℓ) (completionAt D.Kt (D.V.sectFin w.val))

/-- The earlier root-only subfamily is the literal trivial-branch specialization. -/
def trivialBranches : BranchChoices D p := fun _ _ => 1

/-- Genuine native value-profile coefficients, before any additive reconstruction action. -/
def profileCoefficient (r : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) (w : ModFiber D p) :
    (completionAt D.Kt (D.V.sectFin w.val))ˣ :=
  (b i w).1 * (r w).val ^ ((i.val+1)^2)

/-- The precise coefficient root orbit is retained, rather than canceled as a singleton. -/
theorem profileCoefficient_div_gaussian (r : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) (w : ModFiber D p) :
    profileCoefficient D p htwo r b i w / (r w).val ^ ((i.val+1)^2) = (b i w).1 := by
  exact mul_div_cancel_right _ _

/-- Every chosen branch has the full prescribed actual 2ell-th-root order relation. -/
theorem profileCoefficient_twist (r : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) (w : ModFiber D p) :
    (profileCoefficient D p htwo r b i w / (r w).val ^ ((i.val+1)^2))^(2*D.ℓ) = 1 := by
  rw [profileCoefficient_div_gaussian]
  exact (mem_rootsOfUnity _ _).mp (b i w).property

/-- A WHOLE actual native value family defines its own branch profile jointly.
This is only arithmetic realization of supplied twist relations, not an eta identity. -/
def branchesOfTwists (r : RootChoices D p htwo)
    (a : ∀ _i : GaussianLabel D, ∀ w : ModFiber D p,
      (completionAt D.Kt (D.V.sectFin w.val))ˣ)
    (ha : ∀ i w, (a i w / (r w).val^((i.val+1)^2))^(2*D.ℓ) = 1) :
    BranchChoices D p :=
  fun i w => ⟨a i w / (r w).val^((i.val+1)^2),(mem_rootsOfUnity _ _).mpr (ha i w)⟩

/-- The jointly constructed actual branch profile realizes EVERY supplied coefficient. -/
theorem profileCoefficient_branchesOfTwists (r : RootChoices D p htwo)
    (a : ∀ _i : GaussianLabel D, ∀ w : ModFiber D p,
      (completionAt D.Kt (D.V.sectFin w.val))ˣ)
    (ha : ∀ i w, (a i w / (r w).val^((i.val+1)^2))^(2*D.ℓ) = 1)
    (i : GaussianLabel D) (w : ModFiber D p) :
    profileCoefficient D p htwo r (branchesOfTwists D p htwo r a ha) i w = a i w := by
  exact div_mul_cancel _ _

/-- Literal selected-factor inclusion for a native profile coefficient. -/
def packetValue (i : GaussianLabel D) (c : ActualInitialThetaGaussianPilot.Capsule D i → Place D.Kt)
    [hc : ∀ a, Fact (IsOver D.Kt p (c a))]
    (a : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))) :
    Tensor D.Kt (.finite p) c :=
  incl p c (distinguished D i) (finPart D.Kt (c (distinguished D i)))
    (by obtain ⟨w,hw,_⟩ := (hc (distinguished D i)).out; simp only [hw,finPart_finite]) a

/-- Original tensor packet for the SAME place-correlated root and branch profile. -/
def profileSection (r : RootChoices D p htwo) (b : BranchChoices D p)
    (i : GaussianLabel D) : Packet D p i :=
  fun t => packetValue D p i (places D p i t)
    (profileCoefficient D p htwo r b i (t (distinguished D i))).val

/-- No branch has been inserted in the historical trivial-branch specialization. -/
theorem profileSection_trivial (r : RootChoices D p htwo) (i : GaussianLabel D) :
    profileSection D p htwo r (trivialBranches D p) i = gaussianSection D p i htwo r := by
  funext t
  dsimp [profileSection,profileCoefficient,trivialBranches,packetValue,
    gaussianSection,gaussianValue]
  simp only [one_mul]

/-- The exact full-branch region before/after the EXISTING actual additive Ind2 operation. -/
def profileInd2Images (L : ActualTautologicalLogFrobenioid.NativeLogarithm p)
    (i : GaussianLabel D) : Set (Packet D p i) :=
  {y | ∃ r : RootChoices D p htwo, ∃ b : BranchChoices D p,
    ∃ e : Isometries D p L i, y = action D p L i e (profileSection D p htwo r b i)}

/-- The old root-only arithmetic region embeds in the full native branch family.
There is no assertion of the reverse inclusion or of unchanged hulls. -/
theorem rootInd2_subset_profileInd2
    (L : ActualTautologicalLogFrobenioid.NativeLogarithm p) (i : GaussianLabel D) :
    rootInd2Images D p L i htwo ⊆ profileInd2Images D p htwo L i := by
  rintro y ⟨r,e,rfl⟩
  refine ⟨r,trivialBranches D p,e,?_⟩
  rw [profileSection_trivial]

namespace Native
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationAnalytic
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D0 : Iut.InitialThetaData.{u})
variable (p0 : Nat.Primes) (htwo0 : Iut.TwoTorsionRational D0)

/-- Every retained native branch is a genuine signed reciprocal-ell SERIES value.
The identity is within the SAME original holomorphic structure, not a Theta-link. -/
theorem profileCoefficient_mem_nativeSeries
    (r : RootChoices D0 p0 htwo0) (b : BranchChoices D0 p0)
    (i : GaussianLabel D0) (w : ModFiber D0 p0)
    (hw : w.val ∈ D0.VBad) (hb : Iut.IsBadK D0 (D0.V.sectFin w.val))
    (tau : (ActualOriginalThetaQEvaluationPoints.K h27 D0 w.val)ˣ) (htau : tau ^ 2 = -1) :
    profileCoefficient D0 p0 htwo0 r b i w ∈
      standardInverseEllValues h27 D0 htwo0 w.val hw (r w) tau (i.val+1) := by
  apply (standard_value_iff h27 D0 htwo0 w.val hw hb (r w) tau htau
    (i.val+1) (profileCoefficient D0 p0 htwo0 r b i w)).mpr
  exact profileCoefficient_twist D0 p0 htwo0 r b i w

end Native

end Iut.SourceFaithful.ActualInitialThetaNativeValueProfile

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.BranchChoices
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.trivialBranches
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileCoefficient
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileCoefficient_div_gaussian
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileCoefficient_twist
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.branchesOfTwists
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileCoefficient_branchesOfTwists
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.packetValue
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileSection
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileSection_trivial
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.profileInd2Images
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.rootInd2_subset_profileInd2
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeValueProfile.Native.profileCoefficient_mem_nativeSeries
