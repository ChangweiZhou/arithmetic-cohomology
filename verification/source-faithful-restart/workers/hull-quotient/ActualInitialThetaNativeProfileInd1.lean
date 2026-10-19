import ActualInitialThetaNativeProfileHull
import ActualInitialThetaWeightedInd1

/-!
# Actual full native mu-profile under the ENTIRE original procession Ind1

This applies the already checked ORIGINAL categorical
procession and every native realization/capsule permutation to the SAME
whole packet, with the actual q root by place and full mu_(2ell) branch
by Gaussian label/place shared across every summand. Native coefficients
multiply the literal shell BEFORE Ind2 and then full Ind1. No action is
restricted to field automorphisms and no multiplication commutation is used.
The accepted earlier JOINT eta source witness is still distinct from an
instantiated witness. Whole all-integer Ind3, Theta-link and E1/E2 remain
separate; none is an input here.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1
open NumberField Module Filter Topology CategoryTheory Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSourceInd2Family ActualSourceInd2TensorAction
open ActualInitialThetaNativeValueProfile
open scoped Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (nativeLog : ∀ p : Nat.Primes, NativeLogarithm p)
variable (p : Nat.Primes) (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
local instance tupleOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t a)) :=
  placesOver D p i t a

/-- SAME actual correlated full native branch family, with the prescribed order. -/
def correlatedRegion : Set (Packet D p i) :=
  {x | ∃ r : RootChoices D p htwo, ∃ b : BranchChoices D p,
    ∃ e : Isometries D p (nativeLog p) i, ∃ z : Packet D p i,
      z ∈ shell D p (nativeLog p) i ∧
      x = ActualInitialThetaSourcePacket.action D p (nativeLog p) i e
        (profileSection D p htwo r b i * z)}

/-- Correlation is retained before projecting to the native full-profile region. -/
theorem correlated_component_mem {x : Packet D p i}
    (hx : x ∈ correlatedRegion D nativeLog p htwo i) (t : SourceTuple D p i) :
    x t ∈ ActualInitialThetaNativeProfileHull.region D p (nativeLog p) htwo i t := by
  obtain ⟨r,b,e,z,hz,rfl⟩ := hx
  exact ActualInitialThetaNativeProfileHull.profile_shell_ind2_mem D p (nativeLog p) htwo i t
    r b (fun a => e a (t a)) (z t) (hz t)

/-- The WHOLE full-branch packet is bounded from its actual local arithmetic regions. -/
theorem correlated_isBounded : Bornology.IsBounded (correlatedRegion D nativeLog p htwo i) := by
  have hb := Bornology.IsBounded.pi (fun t : SourceTuple D p i =>
    ActualGaussianInd2Hull.ind2Images_isBounded p (nativeLog p) (places D p i t)
      (ActualInitialThetaNativeProfileHull.nativeRegion_isCompact D p (nativeLog p) htwo i t).isBounded)
  apply hb.subset
  intro x hx t _
  exact correlated_component_mem D nativeLog p htwo i hx t

/-- One actual p-power scales the SAME whole branch packet into its literal shell. -/
theorem exists_scale_into_shell :
    ∃ a : ℚ_[p], a ≠ 0 ∧ a • correlatedRegion D nativeLog p htwo i ⊆ shell D p (nativeLog p) i := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (ActualInitialThetaWeightedCorrelated.shell_mem_nhds D p (nativeLog p) i)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (correlated_isBounded D nativeLog p htwo i)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (max R 0 + 1) by positivity) (Padic.norm_p_lt_one (p := (p : ℕ)))
  refine ⟨(p : ℚ_[p]) ^ n,pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply hball
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_pow]
  have hxR : ‖x‖ < max R 0 + 1 := (hR x hx).trans_lt (by have := le_max_left R 0; linarith)
  calc ‖(p : ℚ_[p])‖ ^ n * ‖x‖
      ≤ ‖(p : ℚ_[p])‖ ^ n * (max R 0 + 1) :=
        mul_le_mul_of_nonneg_left hxR.le (by positivity)
    _ < ε := (lt_div_iff₀ (by positivity)).mp hn

/-- Actual whole-packet unit of the SAME full branch coefficients. -/
def profileSectionUnit (r : RootChoices D p htwo) (b : BranchChoices D p) : (Packet D p i)ˣ where
  val := profileSection D p htwo r b i
  inv := fun t => ((ActualInitialThetaNativeProfileHull.coefficientUnit D p htwo i t
    (r (t (distinguished D i))) (b i (t (distinguished D i))))⁻¹).val
  val_inv := by
    funext t
    exact (ActualInitialThetaNativeProfileHull.coefficientUnit D p htwo i t
      (r (t (distinguished D i))) (b i (t (distinguished D i)))).val_inv
  inv_val := by
    funext t
    exact (ActualInitialThetaNativeProfileHull.coefficientUnit D p htwo i t
      (r (t (distinguished D i))) (b i (t (distinguished D i)))).inv_val

/-- Full native branch/Ind2 family is open before the original full procession. -/
theorem correlated_isOpen : IsOpen (correlatedRegion D nativeLog p htwo i) := by
  have heq : correlatedRegion D nativeLog p htwo i =
      ⋃ r : RootChoices D p htwo, ⋃ b : BranchChoices D p,
        ⋃ e : Isometries D p (nativeLog p) i,
          ActualInitialThetaSourcePacket.action D p (nativeLog p) i e ''
            (profileSection D p htwo r b i • shell D p (nativeLog p) i) := by
    ext x
    constructor
    · rintro ⟨r,b,e,z,hz,rfl⟩
      exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨b,
        Set.mem_iUnion.mpr ⟨e,_,⟨z,hz,rfl⟩,rfl⟩⟩⟩
    · intro hx
      obtain ⟨r,hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨b,hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨e,y,⟨z,hz,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨r,b,e,z,hz,rfl⟩
  rw [heq]
  apply isOpen_iUnion
  intro r
  apply isOpen_iUnion
  intro b
  apply isOpen_iUnion
  intro e
  let a := ActualInitialThetaSourcePacket.action D p (nativeLog p) i e
  apply a.toContinuousLinearEquiv.toHomeomorph.isOpenMap
  change IsOpen ((profileSectionUnit D p htwo i r b).mulLeftLinearEquiv
    ℚ_[p] (Packet D p i) '' shell D p (nativeLog p) i)
  exact ((profileSectionUnit D p htwo i r b).mulLeftLinearEquiv
    ℚ_[p] (Packet D p i)).toContinuousLinearEquiv.toHomeomorph.isOpenMap _
      (ActualInitialThetaWeightedInd1.shell_isOpen D nativeLog p i)

/-- Actual trivial source choices give zero before full Ind1, preserving the whole packet. -/
theorem zero_mem_correlated : (0 : Packet D p i) ∈ correlatedRegion D nativeLog p htwo i := by
  refine ⟨chosenRoots D p htwo,trivialBranches D p,fun _ _ => 1,0,?_,?_⟩
  · intro t
    exact (sourceTensorShell p (nativeLog p) (places D p i t)).zero_mem
  · rw [mul_zero,map_zero]

/-- The ACTUAL complete original procession choice type, with no classes removed. -/
abbrev Choices := ActualInitialThetaInd1Procession.Choices D nativeLog (((D.ℓ - 1) / 2) + 1)

/-- The whole original categorical Ind1 orbit of the source-correlated family. -/
def region : Set (Packet D p i) :=
  ⋃ E : Choices D nativeLog,
    ActualInitialThetaInd1Binding.action D nativeLog E p i ''
      correlatedRegion D nativeLog p htwo i

/-- EVERY full original category class/lift/permutation is present. -/
theorem action_mem (E : Choices D nativeLog) {x : Packet D p i}
    (hx : x ∈ correlatedRegion D nativeLog p htwo i) :
    ActualInitialThetaInd1Binding.action D nativeLog E p i x ∈ region D nativeLog p htwo i :=
  Set.mem_iUnion.mpr ⟨E, x, hx, rfl⟩

/-- A uniform bound for the ENTIRE original categorical procession orbit.
In particular the native lifts are not restricted to field automorphisms. -/
theorem region_isBounded : Bornology.IsBounded (region D nativeLog p htwo i) := by
  obtain ⟨a,ha,hsub⟩ :=
    exists_scale_into_shell D nativeLog p htwo i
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


/-- Actual selected-zero relative determinant of the FULL original procession hull. -/
def determinantObject
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :=
  ActualHullFrobenioidObject.determinantObject p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D nativeLog p htwo i R t)

/-- Full selected-zero Galois/cQ3 structure-poly cover data of that SAME actual hull. -/
def cQ3CoverFunctor
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) :=
  ActualHullFrobenioidObject.cQ3CoverFunctor p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D nativeLog p htwo i R t)

instance cQ3CoverFunctor_faithful
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D nativeLog)
    (t : SourceTuple D p i) : (cQ3CoverFunctor D nativeLog p htwo i R t).Faithful :=
  ActualHullFrobenioidObject.cQ3CoverFunctor_faithful p (places D p i t)
    (ActualInitialThetaGaussianHull.zeroLabel D i) (hullUnit D nativeLog p htwo i R t)

end Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.tupleOver
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.correlatedRegion
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.correlated_component_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.correlated_isBounded
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.exists_scale_into_shell
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.profileSectionUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.correlated_isOpen
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.zero_mem_correlated
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.Choices
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.region
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.action_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.region_isBounded
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.region_isOpen
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.choices_nonempty
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.zero_mem
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.componentRegion
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.component_isBounded
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.component_isOpen
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.component_admissible
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.component_hull_exists
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.hullUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.component_subset_hull
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.hull_least
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.determinantObject
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.cQ3CoverFunctor
#print axioms Iut.SourceFaithful.ActualInitialThetaNativeProfileInd1.cQ3CoverFunctor_faithful
