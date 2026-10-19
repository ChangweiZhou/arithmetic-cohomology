import ActualOriginalArchInd1Native
import ActualInitialThetaInd1Binding

/-!
# Full arch procession on the ORIGINAL whole infinite-completion tensor family

III3.11(i)(Ind1), IUT I Definition4.10/Proposition6.9(ii), AbsTopIII5.8(v).
Each (stage,label,place) choice is shared across every actual tensor tuple.
The capsule permutation is LITERALLY the same one as the nonarch procession.
There is no independent per-tuple choice. Negative native additive maps are
allowed; no multiplicativity or selected-label complex linearity is assumed.
The source pi-ball family, hence its already proved least holomorphic hull,
is preserved. This does not construct the all-log/Ind3 family or its q mark.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalArchInd1Tensor
open NumberField Module CategoryTheory
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedArch
open ActualTautologicalLogFrobenioid
open scoped TensorProduct Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (i : GaussianLabel D)

local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v

/-- ENTIRE all-place procession; finite and infinite components share indices. -/
structure ProcessionChoice where
  finite : ActualInitialThetaInd1Procession.Choices D logs (((D.ℓ - 1) / 2) + 1)
  arch : ∀ k : Fin (((D.ℓ - 1) / 2) + 1), ∀ _j : Fin (k.val+1),
    ∀ w : InfinitePlace (ModField D), ActualOriginalArchInd1Native.Choice D (D.V.sectInf w)

/-- Every full arch TM class can extend EVERY fixed finite procession choice. -/
theorem all_classes_present (R : ActualOriginalArchInd1.NativeReconstruction)
    (E : ActualInitialThetaInd1Procession.Choices D logs (((D.ℓ - 1) / 2) + 1))
    (arch : ∀ k : Fin (((D.ℓ - 1) / 2) + 1), ∀ _j : Fin (k.val+1),
      ∀ w : InfinitePlace (ModField D),
        ActualOriginalArchInd1Native.Automorphism D (D.V.sectInf w)) :
    ∃ A : ProcessionChoice D logs,
      A.finite = E ∧ ∀ k j w, (A.arch k j w).1 = arch k j w := by
  classical
  refine ⟨⟨E,fun k j w => (ActualOriginalArchInd1Native.all_classes_present D _ R
    (arch k j w)).choose⟩,rfl,?_⟩
  intro k j w
  exact (ActualOriginalArchInd1Native.all_classes_present D _ R (arch k j w)).choose_spec

/-- Original arch packet choice, before tensoring or detaching any correlations. -/
structure Choice where
  permutation : Label D i ≃ Label D i
  component : ∀ _a : Label D i, ∀ w : InfinitePlace (ModField D),
    ActualOriginalArchInd1Native.Choice D (D.V.sectInf w)

/-- The SAME actual finite/arch permutation, not a fresh arch permutation. -/
def packetChoice (E : ProcessionChoice D logs) : Choice D i where
  permutation := E.finite.1.index (ActualInitialThetaInd1Binding.stage D i)
  component a w := E.arch (ActualInitialThetaInd1Binding.stage D i) a w

def tuplePermutation (π : Label D i ≃ Label D i) : ArchTuple D i ≃ ArchTuple D i where
  toFun t := t ∘ π.symm
  invFun t := t ∘ π
  left_inv t := by funext a; simp only [Function.comp_apply,Equiv.symm_apply_apply]
  right_inv t := by funext a; simp only [Function.comp_apply,Equiv.apply_symm_apply]

/-- Tensor the source additive actions on the actual ORIGINAL completions. -/
def tensorAction (E : Choice D i) (t : ArchTuple D i) :
    ActualInitialThetaWeightedArch.Packet D i t ≃ₗ[ℝ]
      ActualInitialThetaWeightedArch.Packet D i t :=
  PiTensorProduct.congr (fun a => ActualOriginalArchInd1Native.action D _ (E.component a (t a)))

/-- Genuine factor AND tuple reindexing at the source capsule permutation. -/
def tensorPermutation (π : Label D i ≃ Label D i) (t : ArchTuple D i) :
    ActualInitialThetaWeightedArch.Packet D i t ≃ₗ[ℝ]
      ActualInitialThetaWeightedArch.Packet D i (tuplePermutation D i π t) :=
  PiTensorProduct.reindex ℝ (fun a => ActualInitialThetaWeightedArch.Factor D i t a) π

def componentAction (E : Choice D i) (t : ArchTuple D i) :
    ActualInitialThetaWeightedArch.Packet D i t ≃ₗ[ℝ]
      ActualInitialThetaWeightedArch.Packet D i (tuplePermutation D i E.permutation t) :=
  (tensorAction D i E t).trans (tensorPermutation D i E.permutation t)

theorem componentAction_tprod (E : Choice D i) (t : ArchTuple D i)
    (z : ∀ a, ActualInitialThetaWeightedArch.Factor D i t a) :
    componentAction D i E t (PiTensorProduct.tprod ℝ z) =
      PiTensorProduct.tprod ℝ (fun a => ActualOriginalArchInd1Native.action D _
        (E.component (E.permutation.symm a) (t (E.permutation.symm a)))
          (z (E.permutation.symm a))) := by
  change PiTensorProduct.reindex ℝ
    (fun a => ActualInitialThetaWeightedArch.Factor D i t a) E.permutation
    (PiTensorProduct.congr (fun a => ActualOriginalArchInd1Native.action D _
      (E.component a (t a))) (PiTensorProduct.tprod ℝ z)) = _
  rw [PiTensorProduct.congr_tprod,PiTensorProduct.reindex_tprod]

/-- Every actual TM class/lift preserves the true source pi-balls after tensoring. -/
theorem componentAction_region (E : Choice D i) (t : ArchTuple D i) :
    componentAction D i E t '' elementaryRegion D i t ⊆
      elementaryRegion D i (tuplePermutation D i E.permutation t) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rw [componentAction_tprod]
  refine ⟨_,?_,rfl⟩
  intro a
  rw [ActualOriginalArchInd1Native.action_norm]
  exact hz _

/-- Whole original tensor family, without replacement by coordinate C^n. -/
abbrev WholePacket := ∀ t : ArchTuple D i, ActualInitialThetaWeightedArch.Packet D i t

def shell : Set (WholePacket D i) := {x | ∀ t, x t ∈ elementaryRegion D i t}

/-- One shared full procession choice acts on the WHOLE original tuple family. -/
def action (E : Choice D i) : WholePacket D i ≃ₗ[ℝ] WholePacket D i :=
  (LinearEquiv.piCongrRight (componentAction D i E)).trans
    (LinearEquiv.piCongrLeft ℝ (fun t => ActualInitialThetaWeightedArch.Packet D i t)
      (tuplePermutation D i E.permutation))

theorem action_apply (E : Choice D i) (x : WholePacket D i) (t : ArchTuple D i) :
    action D i E x (tuplePermutation D i E.permutation t) = componentAction D i E t (x t) := by
  change (Equiv.piCongrLeft (fun t => ActualInitialThetaWeightedArch.Packet D i t)
    (tuplePermutation D i E.permutation)) (fun s => componentAction D i E s (x s))
      ((tuplePermutation D i E.permutation) t) = _
  exact Equiv.piCongrLeft_apply_apply _ _ _ t

theorem action_shell (E : Choice D i) : action D i E '' shell D i ⊆ shell D i := by
  rintro _ ⟨x,hx,rfl⟩ t
  obtain ⟨s,rfl⟩ := (tuplePermutation D i E.permutation).surjective t
  rw [action_apply]
  exact componentAction_region D i E s ⟨x s,hx s,rfl⟩

/-- Literal full identity, used only to prove the whole possible-image family
contains the original shell; arbitrary nonidentity classes are still retained. -/
def identityChoice : Choice D i where
  permutation := Equiv.refl _
  component _ w := ActualOriginalArchInd1Native.identity D (D.V.sectInf w)

theorem componentAction_identity (t : ArchTuple D i) :
    componentAction D i (identityChoice D i) t = LinearEquiv.refl ℝ _ := by
  apply LinearEquiv.ext
  intro x
  change componentAction D i (identityChoice D i) t x = x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r z =>
    rw [map_smul,componentAction_tprod]
    simp only [identityChoice,Equiv.refl_symm,Equiv.refl_apply,
      ActualOriginalArchInd1Native.action_identity,LinearEquiv.refl_apply]
  | add x y hx hy => rw [map_add,hx,hy]

theorem action_identity (x : WholePacket D i) : action D i (identityChoice D i) x = x := by
  funext t
  have h := action_apply D i (identityChoice D i) x t
  exact h.trans (LinearEquiv.congr_fun (componentAction_identity D i t) (x t))

/-- Full identity finite category classes, retaining their whole native lift. -/
def identityProcession
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    ProcessionChoice D logs := by
  let e := ActualNonarchPrimeStripProcession.nativeInd1Choice D
    (((D.ℓ - 1) / 2) + 1) (fun _ => Equiv.refl _) (fun _ _ => 𝟙 _)
  exact ⟨⟨e,(ActualInitialThetaInd1Procession.lift_nonempty D logs R e).some⟩,
    fun _ _ w => ActualOriginalArchInd1Native.identity D (D.V.sectInf w)⟩

theorem packetChoice_identity
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    packetChoice D logs i (identityProcession D logs R) = identityChoice D i := rfl

/-- The original all-place procession acts on the arch source family. -/
def region : Set (WholePacket D i) :=
  ⋃ E : ProcessionChoice D logs, action D i (packetChoice D logs i E) '' shell D i

/-- Full arch Ind1 leaves precisely the prescribed original pi-ball tensor family.
Only earlier native reconstruction supplies a finite identity-class lift. -/
theorem region_eq_shell
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    region D logs i = shell D i := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
    exact action_shell D i (packetChoice D logs i E) hx
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨identityProcession D logs R,x,hx,by
      rw [packetChoice_identity,action_identity]⟩

/-- Actual original tuple projection of the WHOLE full all-place procession orbit. -/
def componentRegion (t : ArchTuple D i) :
    Set (ActualInitialThetaWeightedArch.Packet D i t) :=
  (fun x : WholePacket D i => x t) '' region D logs i

/-- Shared whole-family choices do not enlarge the prescribed arch source ball tensor.
The reverse inclusion is realized by a genuine WHOLE source packet. -/
theorem componentRegion_eq
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : ArchTuple D i) :
    componentRegion D logs i t = elementaryRegion D i t := by
  classical
  unfold componentRegion
  rw [region_eq_shell D logs i R]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx t
  · intro x hx
    let z : WholePacket D i := Function.update (fun s => piTensor D i s) t x
    refine ⟨z,?_,?_⟩
    · intro s
      by_cases h : s = t
      · subst s; simpa only [z,Function.update_self] using hx
      · simpa only [z,Function.update_of_ne h] using piTensor_mem D i s
    · exact Function.update_self _ _ _

/-- After full arch Ind1 the actual existing source holomorphic hull still contains
EVERY source-generated component. This is derived from the exact family equality. -/
theorem component_subset_hull
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : ArchTuple D i) :
    componentRegion D logs i t ⊆ holomorphicHull D i t := by
  rw [componentRegion_eq D logs i R]
  exact elementary_subset_hull D i t

/-- Actual leastness, now for the FULL original arch categorical/procession family. -/
theorem component_hull_least
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : ArchTuple D i)
    (b : (ActualInitialThetaWeightedArch.Packet D i t)ˣ)
    (hb : componentRegion D logs i t ⊆
      (b : ActualInitialThetaWeightedArch.Packet D i t) • structurePolydisc D i t) :
    holomorphicHull D i t ⊆
      (b : ActualInitialThetaWeightedArch.Packet D i t) • structurePolydisc D i t := by
  rw [componentRegion_eq D logs i R] at hb
  exact hull_least D i t b hb

end Iut.SourceFaithful.ActualOriginalArchInd1Tensor
