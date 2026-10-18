import ActualInitialThetaWeightedGlobal
import ActualInitialThetaInd1Binding

/-!
# Original root/Ism correlations BEFORE the weighted global application

A single ORIGINAL root is chosen by place and a single native Ind2 isometry
by(label,place), shared across every completion-tensor summand. The actual
Gaussian values multiply the literal native shell BEFORE this additive action.
The component hulls already used in the checked global application are proved
to be the hulls of the projections of THIS correlated original arithmetic
family. No independently chosen tuple family is substituted for it.

This is still Gaussian/root/Ind2, before the full original procession Ind1
and noninvertible all-integer log/Ind3 operations. The latter remain separate.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedCorrelated
open NumberField Module Filter Topology Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualSourceInd2Family ActualSourceInd2TensorAction
open ActualGaussianInd2Hull
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

local instance tupleOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t a)) :=
  placesOver D p i t a

/-- Literal whole original arithmetic family, with source choices correlated globally. -/
def region : Set (Packet D p i) :=
  {x | ∃ r : RootChoices D p htwo, ∃ e : Isometries D p L i,
    ∃ z : Packet D p i, z ∈ shell D p L i ∧
      x = ActualInitialThetaSourcePacket.action D p L i e (gaussianSection D p i htwo r * z)}

/-- A member has the original Gaussian-then-additive-action order in EVERY summand. -/
theorem component_mem {x : Packet D p i} (hx : x ∈ region D p L htwo i)
    (t : SourceTuple D p i) :
    x t ∈ ActualInitialThetaGaussianHull.region D p L htwo i t := by
  obtain ⟨r,e,z,hz,rfl⟩ := hx
  change tensorAction p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) (fun a => e a (t a))
    (gaussianValue D p i (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) (r (t (distinguished D i))).val * z t) ∈ _
  refine Set.mem_iUnion.mpr ⟨fun a => e a (t a), ⟨_, ?_, rfl⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨_, ⟨(r (t (distinguished D i))).val,
    (r (t (distinguished D i))).property, rfl⟩, ⟨z t, hz t, rfl⟩⟩

/-- Extend ONE genuine local root choice to the WHOLE original place system. -/
def extendRoots (t : SourceTuple D p i)
    (z : rootFiber D htwo (D.V.sectFin (t (distinguished D i)).val)) :
    RootChoices D p htwo := by
  classical
  intro w
  by_cases h : w = t (distinguished D i)
  · subst w; exact z
  · exact chosenRoots D p htwo w

@[simp] theorem extendRoots_at (t : SourceTuple D p i)
    (z : rootFiber D htwo (D.V.sectFin (t (distinguished D i)).val)) :
    extendRoots D p htwo i t z (t (distinguished D i)) = z := by
  classical
  simp [extendRoots]

/-- Extend local factor choices while keeping one choice by(label,place). -/
def extendIsm (t : SourceTuple D p i) (e : TensorIsm p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) :
    Isometries D p L i := by
  classical
  intro a w
  by_cases h : w = t a
  · subst w; exact e a
  · exact 1

@[simp] theorem extendIsm_at (t : SourceTuple D p i)
    (e : TensorIsm p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) (a : Label D i) :
    extendIsm D p L i t e a (t a) = e a := by
  classical
  simp [extendIsm]

/-- The actual shell tuple extension uses zero in the OTHER tensor summands,
not a replacement for the source place family or its weighted divisors. -/
def extendShell (t : SourceTuple D p i)
    (z : Tensor D.Kt (.finite p) (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) : Packet D p i := by
  classical
  exact Pi.single t z

@[simp] theorem extendShell_at (t : SourceTuple D p i)
    (z : Tensor D.Kt (.finite p) (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) : extendShell D p i t z t = z := by
  classical
  simp [extendShell]

theorem extendShell_mem (t : SourceTuple D p i)
    (z : Tensor D.Kt (.finite p) (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))
    (hz : z ∈ sourceTensorShell p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) :
    extendShell D p i t z ∈ shell D p L i := by
  classical
  intro s
  by_cases h : s = t
  · subst s
    simpa only [extendShell_at] using hz
  · simp only [extendShell, Pi.single_eq_of_ne h]
    exact (sourceTensorShell p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) s)).zero_mem

/-- EXACT projection equality: all component hull inputs come from the SAME
correlated ORIGINAL family, not an unrelated independently chosen tuple model. -/
theorem projection_eq (t : SourceTuple D p i) :
    (fun x : Packet D p i => x t) '' region D p L htwo i =
      ActualInitialThetaGaussianHull.region D p L htwo i t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact component_mem D p L htwo i hx t
  · intro x hx
    obtain ⟨e,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a,⟨z,hz,rfl⟩,s,hs,rfl⟩ := Set.mem_iUnion₂.mp hy
    let r := extendRoots D p htwo i t ⟨z,hz⟩
    let e' := extendIsm D p L i t e
    let s' := extendShell D p i t s
    refine ⟨ActualInitialThetaSourcePacket.action D p L i e'
      (gaussianSection D p i htwo r * s'),
        ⟨r,e',s',extendShell_mem D p L i t s hs,rfl⟩, ?_⟩
    change tensorAction p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) (fun a => e' a (t a))
      (gaussianValue D p i (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) (r (t (distinguished D i))).val * s' t) = _
    have he : (fun a => e' a (t a)) = e := by
      funext a
      exact extendIsm_at D p L i t e a
    rw [he]
    change tensorAction p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) e
      (gaussianValue D p i (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
        ((extendRoots D p htwo i t ⟨z,hz⟩ (t (distinguished D i))).val) *
          extendShell D p i t s t) = _
    rw [extendRoots_at, extendShell_at]
    rfl

/-- Literal original hull value, with the source tuple-place abbreviation unfolded. -/
def actualHullValue (t : SourceTuple D p i) :
    Tensor D.Kt (.finite p) (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) :=
  (ActualInitialThetaGaussianHull.hullUnit D p L htwo i t).val

/-- The ACTUAL whole source-correlated family reaches all component hulls
used by the proved weighted global application. -/
theorem component_hull {x : Packet D p i} (hx : x ∈ region D p L htwo i)
    (t : SourceTuple D p i) :
    x t ∈ actualHullValue D p L htwo i t •
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  have h := ActualInitialThetaGaussianHull.region_subset_hull D p L htwo i t
    (component_mem D p L htwo i hx t)
  simpa only [actualHullValue, ActualInitialThetaSourcePacket.places] using h

/-- The WHOLE actual correlated source family is bounded, retaining every summand. -/
theorem region_isBounded : Bornology.IsBounded (region D p L htwo i) := by
  have hb := Bornology.IsBounded.pi (fun t : SourceTuple D p i =>
    ind2Images_isBounded p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)
      (nativeGaussianRegion_isCompact p L D htwo i (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)).isBounded)
  apply hb.subset
  intro x hx t _
  exact component_mem D p L htwo i hx t

/-- Literal whole original shell is compact, not a replacement compact subset. -/
theorem shell_isCompact : IsCompact (shell D p L i) :=
  isCompact_pi_infinite (fun t : SourceTuple D p i =>
    ActualSourceTensorHull.sourceTensorShell_isCompact p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))

/-- The SAME whole native shell is a genuine neighborhood of zero. -/
theorem shell_mem_nhds : shell D p L i ∈ nhds (0 : Packet D p i) := by
  have h := set_pi_mem_nhds (x := (0 : Packet D p i)) Set.finite_univ
    (fun t _ => ActualSourceTensorHull.sourceTensorShell_mem_nhds p L (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))
  convert h using 1
  ext x
  simp only [shell, sourceShell, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rfl

/-- One genuine p-power scales the ENTIRE correlated packet into its literal shell.
This is a derived arithmetic bound before applying full original Ind1. -/
theorem exists_scale_into_shell :
    ∃ a : ℚ_[p], a ≠ 0 ∧ a • region D p L htwo i ⊆ shell D p L i := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (shell_mem_nhds D p L i)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (region_isBounded D p L htwo i)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (max R 0 + 1) by positivity) (Padic.norm_p_lt_one (p := (p : ℕ)))
  refine ⟨(p : ℚ_[p]) ^ n, pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero), ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply hball
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_pow]
  have hxR : ‖x‖ < max R 0 + 1 := (hR x hx).trans_lt (by have := le_max_left R 0; linarith)
  calc ‖(p : ℚ_[p])‖ ^ n * ‖x‖
      ≤ ‖(p : ℚ_[p])‖ ^ n * (max R 0 + 1) :=
        mul_le_mul_of_nonneg_left hxR.le (by positivity)
    _ < ε := (lt_div_iff₀ (by positivity)).mp hn

end Iut.SourceFaithful.ActualInitialThetaWeightedCorrelated
