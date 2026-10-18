import ActualInitialThetaWeightedCorrelated

/-!
# The original FULL procession Ind1 acts on the same correlated arithmetic family

III3.11(i)(Ind1), Proposition1.2(vi), IUT I Definition4.10 and
Proposition6.9(ii).  The indexing type below is the ENTIRE original
procession: its actual category-equivalence classes, all native arithmetic
realization fibers and every capsule permutation.  The original root by
place and Ind2 by(label,place) choices remain shared across the packet.

Boundedness follows from the proved single p-power bound into the literal
whole native shell and the actual procession action on that SAME shell.
No multiplicativity of the additive native action, independent per-tuple
replacement, all-log/Ind3 operation or fixed-q comparison is asserted.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedInd1
open NumberField Module Filter Topology CategoryTheory Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSourceInd2Family ActualSourceInd2TensorAction
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (nativeLog : ∀ p : Nat.Primes, NativeLogarithm p)
variable (p : Nat.Primes) (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

local instance tupleOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t a)) :=
  placesOver D p i t a

/-- The ACTUAL complete original procession choice type, with no classes removed. -/
abbrev Choices := ActualInitialThetaInd1Procession.Choices D nativeLog (((D.ℓ - 1) / 2) + 1)

/-- The whole original categorical Ind1 orbit of the source-correlated family. -/
def region : Set (Packet D p i) :=
  ⋃ E : Choices D nativeLog,
    ActualInitialThetaInd1Binding.action D nativeLog E p i ''
      ActualInitialThetaWeightedCorrelated.region D p (nativeLog p) htwo i

/-- EVERY full original category class/lift/permutation is present. -/
theorem action_mem (E : Choices D nativeLog) {x : Packet D p i}
    (hx : x ∈ ActualInitialThetaWeightedCorrelated.region D p (nativeLog p) htwo i) :
    ActualInitialThetaInd1Binding.action D nativeLog E p i x ∈ region D nativeLog p htwo i :=
  Set.mem_iUnion.mpr ⟨E, x, hx, rfl⟩

/-- A uniform bound for the ENTIRE original categorical procession orbit.
In particular the native lifts are not restricted to field automorphisms. -/
theorem region_isBounded : Bornology.IsBounded (region D nativeLog p htwo i) := by
  obtain ⟨a,ha,hsub⟩ :=
    ActualInitialThetaWeightedCorrelated.exists_scale_into_shell D p (nativeLog p) htwo i
  have hb := ((ActualInitialThetaWeightedCorrelated.shell_isCompact D p (nativeLog p) i).image
    (continuous_const_smul a⁻¹)).isBounded
  apply hb.subset
  rintro y hy
  obtain ⟨E,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨ActualInitialThetaInd1Binding.action D nativeLog E p i (a • x),
    ActualInitialThetaInd1Binding.action_shell D nativeLog E p i
      ⟨a • x,hsub ⟨x,hx,rfl⟩,rfl⟩, ?_⟩
  rw [map_smul]
  exact inv_smul_smul₀ ha _

/-- All factors of the actual source Gaussian section are genuine tensor units. -/
def gaussianSectionUnit (r : RootChoices D p htwo) : (Packet D p i)ˣ where
  val := gaussianSection D p i htwo r
  inv := fun t => ↑((gaussianUnit D p i
    (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
      ((r (t (distinguished D i))).val))⁻¹)
  val_inv := by
    funext t
    exact (gaussianUnit D p i
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
      ((r (t (distinguished D i))).val)).val_inv
  inv_val := by
    funext t
    exact (gaussianUnit D p i
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
      ((r (t (distinguished D i))).val)).inv_val

/-- Openness is for the literal whole native source shell. -/
theorem shell_isOpen : IsOpen (shell D p (nativeLog p) i) := by
  have h := isOpen_set_pi Set.finite_univ (fun t _ =>
    ActualSourceTensorHull.sourceTensorShell_isOpen p (nativeLog p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))
  convert h using 1
  ext x
  simp only [shell,sourceShell,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
  rfl

/-- The correlated original region is open BEFORE applying full Ind1. -/
theorem correlated_isOpen :
    IsOpen (ActualInitialThetaWeightedCorrelated.region D p (nativeLog p) htwo i) := by
  have heq : ActualInitialThetaWeightedCorrelated.region D p (nativeLog p) htwo i =
      ⋃ r : RootChoices D p htwo, ⋃ e : Isometries D p (nativeLog p) i,
        ActualInitialThetaSourcePacket.action D p (nativeLog p) i e ''
          (gaussianSection D p i htwo r • shell D p (nativeLog p) i) := by
    ext x
    constructor
    · rintro ⟨r,e,z,hz,rfl⟩
      exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨e,_,⟨z,hz,rfl⟩,rfl⟩⟩
    · intro hx
      obtain ⟨r,hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨e,y,⟨z,hz,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨r,e,z,hz,rfl⟩
  rw [heq]
  apply isOpen_iUnion
  intro r
  apply isOpen_iUnion
  intro e
  let a := ActualInitialThetaSourcePacket.action D p (nativeLog p) i e
  apply a.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  change IsOpen ((gaussianSectionUnit D p htwo i r).mulLeftLinearEquiv
    ℚ_[p] (Packet D p i) '' shell D p (nativeLog p) i)
  exact ((gaussianSectionUnit D p htwo i r).mulLeftLinearEquiv
    ℚ_[p] (Packet D p i)).toContinuousLinearEquiv.toHomeomorph.isOpenMap _
      (shell_isOpen D nativeLog p i)

/-- The WHOLE original Ind1 orbit is open; no finite-image restriction is used. -/
theorem region_isOpen : IsOpen (region D nativeLog p htwo i) :=
  isOpen_iUnion fun E => by
    let e := ActualInitialThetaInd1Binding.action D nativeLog E p i
    exact e.toContinuousLinearEquiv.toHomeomorph.isOpenMap _
      (correlated_isOpen D nativeLog p htwo i)

/-- The earlier, exactly named native reconstruction theorem supplies actual
lifts of the original identity category classes, hence a nonempty full family. -/
theorem choices_nonempty
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog) :
    Nonempty (Choices D nativeLog) := by
  let e := ActualNonarchPrimeStripProcession.nativeInd1Choice D
    (((D.ℓ - 1) / 2) + 1) (fun _ => Equiv.refl _) (fun _ _ => 𝟙 _)
  obtain ⟨l⟩ := ActualInitialThetaInd1Procession.lift_nonempty D nativeLog R e
  exact ⟨⟨e,l⟩⟩

/-- Zero is in the actual original Gaussian/root/Ind2 family. -/
theorem zero_mem_correlated :
    (0 : Packet D p i) ∈ ActualInitialThetaWeightedCorrelated.region D p (nativeLog p) htwo i := by
  refine ⟨chosenRoots D p htwo,fun _ _ => 1,0,?_,?_⟩
  · intro t
    exact (sourceTensorShell p (nativeLog p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)).zero_mem
  · rw [mul_zero,map_zero]

/-- Genuine nonemptiness of the entire original Ind1 family, from the earlier
native reconstruction input; no comparison or boundedness premise is used. -/
theorem zero_mem
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog) :
    (0 : Packet D p i) ∈ region D nativeLog p htwo i := by
  obtain ⟨E⟩ := choices_nonempty D nativeLog R
  simpa only [map_zero] using action_mem D nativeLog p htwo i E
    (zero_mem_correlated D nativeLog p htwo i)

/-- The original source-tuple projection of the full correlated Ind1 family. -/
def componentRegion (t : SourceTuple D p i) :
    Set (Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) :=
  (fun x : Packet D p i => x t) '' region D nativeLog p htwo i

/-- Every actual component remains bounded, uniformly over ALL original Ind1 choices. -/
theorem component_isBounded (t : SourceTuple D p i) :
    Bornology.IsBounded (componentRegion D nativeLog p htwo i t) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (region_isBounded D nativeLog p htwo i)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (norm_le_pi_norm x t).trans (hR x hx)

/-- Projection is open on the actual finite product of completion tensors. -/
theorem component_isOpen (t : SourceTuple D p i) :
    IsOpen (componentRegion D nativeLog p htwo i t) :=
  isOpenMap_eval t _ (region_isOpen D nativeLog p htwo i)

/-- Actual finite positive-volume admissibility after the FULL original Ind1
procession, including every category class, lift and label permutation. -/
theorem component_admissible
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :
    componentRegion D nativeLog p htwo i t ∈ admissible (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  have hn : (componentRegion D nativeLog p htwo i t).Nonempty :=
    ⟨0,0,zero_mem D nativeLog p htwo i R,rfl⟩
  have hb := component_isBounded D nativeLog p htwo i t
  have ho := component_isOpen D nativeLog p htwo i t
  exact ⟨hn,hb.isCompact_closure,ho.measurableSet,ho.measure_pos _ hn,hb.measure_lt_top⟩

/-- The real arithmetic least hull now exists for the FULL original Ind1 component. -/
theorem component_hull_exists
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :
    ∃ a : (Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))ˣ,
      componentRegion D nativeLog p htwo i t ⊆
        a.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) ∧
      ∀ b : (Tensor D.Kt (.finite p)
        (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))ˣ,
        componentRegion D nativeLog p htwo i t ⊆
          b.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) →
        a.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) ⊆
          b.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  obtain ⟨a,ha,hsub,hleast⟩ := exists_leastHull_finite p
    (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
    (component_admissible D nativeLog p htwo i R t)
  obtain ⟨a,rfl⟩ := ha
  exact ⟨a,hsub,fun b hb => hleast b b.isUnit hb⟩

/-- No new hull premise: this generator is selected from the proved original
full-procession arithmetic component's least hull. -/
def hullUnit (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :
    (Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))ˣ :=
  Classical.choose (component_hull_exists D nativeLog p htwo i R t)

/-- Every original full-procession image lies in that genuine arithmetic hull. -/
theorem component_subset_hull
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :
    componentRegion D nativeLog p htwo i t ⊆
      (hullUnit D nativeLog p htwo i R t).val •
        integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) :=
  (Classical.choose_spec (component_hull_exists D nativeLog p htwo i R t)).1

/-- Leastness retains the actual hull operation rather than a chosen scalar bound. -/
theorem hull_least
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i)
    (b : (Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))ˣ)
    (hb : componentRegion D nativeLog p htwo i t ⊆
      b.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) :
    (hullUnit D nativeLog p htwo i R t).val •
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) ⊆
      b.val • integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) :=
  (Classical.choose_spec (component_hull_exists D nativeLog p htwo i R t)).2 b hb

end Iut.SourceFaithful.ActualInitialThetaWeightedInd1
