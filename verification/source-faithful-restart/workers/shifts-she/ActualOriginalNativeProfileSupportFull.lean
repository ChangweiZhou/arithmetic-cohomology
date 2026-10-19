import ActualOriginalNativeProfileSupportLocal
import ActualInitialThetaNativeProfileInd1

/-!
# Good-prime least hull of the SAME complete native-profile procession family

The larger-family upper bound uses EVERY original root/mu coefficient BEFORE
additive Ind2. Its lower witness uses the retained trivial branch only. The
full original procession onto-shell law retains its category classes, native
lifts, place correlations and label permutations. No independent tuple
choices, multiplicative interpretation of additive maps, or E1/E2 assumption.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalNativeProfileSupportFull
open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedSupport
open ActualInitialThetaNativeValueProfile ActualInitialThetaWeightedGoodHull
open ActualSourceInd2TensorAction
open scoped Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)
include hp
local instance tupleOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t a)) :=
  placesOver D p i t a

/-- The retained trivial branch gives1 across the SAME original whole packet. -/
theorem chosen_profileSection_one :
    profileSection D p htwo (chosenRoots D p htwo) (trivialBranches D p) i = 1 := by
  rw [profileSection_trivial]
  exact ActualOriginalInd1GoodSupport.GoodPrime.chosen_gaussianSection_one D p i htwo QI hp

/-- The COMPLETE correlated native profile equals the literal shell at genuine good primes.
The upper direction covers all independent original label/place branches. -/
theorem correlated_region_eq_shell :
    ActualInitialThetaNativeProfileInd1.correlatedRegion D logs p htwo i =
      shell D p (logs p) i := by
  apply Set.Subset.antisymm
  · intro x hx t
    exact ActualOriginalNativeProfileSupportLocal.region_subset_shell D p (logs p) htwo i QI hp t
      (ActualInitialThetaNativeProfileInd1.correlated_component_mem D logs p htwo i hx t)
  · intro x hx
    refine ⟨chosenRoots D p htwo,trivialBranches D p,fun _ _ => 1,x,hx,?_⟩
    rw [chosen_profileSection_one D p htwo i QI hp,one_mul]
    funext t
    exact (tensorAction_identity D p (logs p) i t (x t)).symm

/-- ALL original procession choices act on the SAME complete profile region.
Reconstruction is used only for nonemptiness of the original choice type. -/
theorem ind1_region_eq_shell
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    ActualInitialThetaNativeProfileInd1.region D logs p htwo i = shell D p (logs p) i := by
  change (⋃ E : ActualInitialThetaNativeProfileInd1.Choices D logs,
    ActualInitialThetaInd1Binding.action D logs E p i ''
      ActualInitialThetaNativeProfileInd1.correlatedRegion D logs p htwo i) = _
  rw [correlated_region_eq_shell D p logs htwo i QI hp]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
    rw [ActualOriginalInd1GoodSupport.processionAction_shell_eq] at hx
    exact hx
  · intro x hx
    obtain ⟨E⟩ := ActualInitialThetaNativeProfileInd1.choices_nonempty D logs R
    apply Set.mem_iUnion.mpr
    refine ⟨E,?_⟩
    rw [ActualOriginalInd1GoodSupport.processionAction_shell_eq]
    exact hx

/-- Projection retains the original tuple, after the WHOLE correlated procession action. -/
theorem component_eq_sourceShell
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    ActualInitialThetaNativeProfileInd1.componentRegion D logs p htwo i t =
      (sourceTensorShell p (logs p)
        (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) :
        Set (Tensor D.Kt (.finite p)
          (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))) := by
  rw [ActualInitialThetaNativeProfileInd1.componentRegion,
    ind1_region_eq_shell D p logs htwo i QI hp R]
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact hy t
  · intro x hx
    exact ⟨ActualInitialThetaWeightedCorrelated.extendShell D p i t x,
      ActualInitialThetaWeightedCorrelated.extendShell_mem D p (logs p) i t x hx,
      ActualInitialThetaWeightedCorrelated.extendShell_at D p i t x⟩

/-- Every enlarged-family output lies in the actual maximal order at these good primes. -/
theorem component_subset_integral
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    ActualInitialThetaNativeProfileInd1.componentRegion D logs p htwo i t ⊆
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  rw [component_eq_sourceShell D p logs htwo i QI hp R t]
  have he := sourceTensorShell_eq_order D p (logs p) i QI hp t
  simp only [places] at he
  rw [he]
  exact order_subset_integral p _

/-- The larger family's actual component contains1, with all original correlations retained. -/
theorem one_mem_component
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    (1 : Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) ∈
      ActualInitialThetaNativeProfileInd1.componentRegion D logs p htwo i t := by
  rw [component_eq_sourceShell D p logs htwo i QI hp R t]
  have he := sourceTensorShell_eq_order D p (logs p) i QI hp t
  simp only [places] at he
  rw [he]
  exact one_mem_order p _

/-- Exact ACTUAL full native-profile/Ind1 least-hull normalization at good primes. -/
theorem hull_eq_integral
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    (ActualInitialThetaNativeProfileInd1.hullUnit D logs p htwo i R t).val •
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) =
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  apply Set.Subset.antisymm
  · have h := ActualInitialThetaNativeProfileInd1.hull_least D logs p htwo i R t 1
      (by simpa only [Units.val_one,one_smul] using
        component_subset_integral D p logs htwo i QI hp R t)
    simpa only [Units.val_one,one_smul] using h
  · have hone := ActualInitialThetaNativeProfileInd1.component_subset_hull D logs p htwo i R t
      (one_mem_component D p logs htwo i QI hp R t)
    obtain ⟨y,hy,he⟩ := hone
    intro x hx
    refine ⟨y*x,mul_mem_integral p _ hy hx,?_⟩
    change (ActualInitialThetaNativeProfileInd1.hullUnit D logs p htwo i R t).val * (y*x) = x
    change (ActualInitialThetaNativeProfileInd1.hullUnit D logs p htwo i R t).val * y = 1 at he
    rw [← mul_assoc,he,one_mul]

end Iut.SourceFaithful.ActualOriginalNativeProfileSupportFull
