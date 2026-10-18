import ActualInitialThetaSourcePacket
import ActualSourceInd1TensorAction

/-!
# Original initial-Theta packet: full categorical Ind1 AND full label permutations

III3.11(i)(Ind1), IUT I Definition4.10 and §0pp33-35.
These are the actual original D.V chosen completion tensor packets. One
actual category-class/native lift is chosen by(label,place), shared across
EVERY tensor summand. Every finite capsule permutation is retained too;
its action genuinely reindexes the tensor factors AND the place tuples.
No permutation is substituted for the actual arithmetic component maps.

This file connects the whole native finite-place Ind1 action to the literal
native source shell. The original theta Kummer/Ind3 family remains separate.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaInd1Packet

open NumberField Module Iut.LocalConstruct
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot
open ActualSourceInd2TensorAction ActualSourceInd2Family
open ActualTautologicalLogFrobenioid ActualNativeCategoryReconstruction
open ActualSourceInd1TensorAction

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (p : Nat.Primes) (L : NativeLogarithm p) (i : GaussianLabel D)

local instance chosenOver (a : Label D i) (w : ModFiber D p) :
    Fact (IsOver D.Kt p (Place.finite (chosen D p i a w))) :=
  ⟨(isOver_finite_iff p _).mpr (ActualSourceDeterminantWeights.chosen_residueChar p
    (chosen D p i) a w)⟩

/-- Every source choice retains a true category-equivalence class and its WHOLE native lift. -/
structure Choice where
  permutation : Label D i ≃ Label D i
  component : ∀ a w, FactorChoice p L (Place.finite (chosen D p i a w))

/-- The real change in the source place-product indexing induced by the capsule permutation. -/
def tuplePermutation (π : Label D i ≃ Label D i) : SourceTuple D p i ≃ SourceTuple D p i where
  toFun t := t ∘ π.symm
  invFun t := t ∘ π
  left_inv t := by funext a;simp only[Function.comp_apply,Equiv.symm_apply_apply]
  right_inv t := by funext a;simp only[Function.comp_apply,Equiv.apply_symm_apply]

/-- GENUINE reindexing of the original tensor factors, not an action only on finite labels. -/
def tensorPermutation (π : Label D i ≃ Label D i) (t : SourceTuple D p i) :
    Tensor D.Kt (.finite p) (places D p i t) ≃ₗ[ℚ_[p]]
      Tensor D.Kt (.finite p) (places D p i (tuplePermutation D p i π t)) :=
  PiTensorProduct.reindex ℚ_[p] (fun a => Factor D.Kt p (places D p i t a)) π

/-- Pure native tensors transform with the source's full label permutation. -/
theorem tensorPermutation_tprod (π : Label D i ≃ Label D i) (t : SourceTuple D p i)
    (x : ∀ a, Factor D.Kt p (places D p i t a)) :
    tensorPermutation D p i π t (PiTensorProduct.tprod ℚ_[p] x) =
      PiTensorProduct.tprod ℚ_[p] (fun a => x (π.symm a)) :=
  PiTensorProduct.reindex_tprod π x

/-- Reindexing preserves the actual source log-unit tensor shell, retaining all factors. -/
theorem tensorPermutation_shell (π : Label D i ≃ Label D i) (t : SourceTuple D p i) :
    tensorPermutation D p i π t ''
      (sourceTensorShell p L (places D p i t) : Set (Tensor D.Kt (.finite p) (places D p i t))) ⊆
      sourceTensorShell p L (places D p i (tuplePermutation D p i π t)) := by
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw[tensorPermutation_tprod]
    apply Submodule.subset_span
    exact ⟨fun b => a (π.symm b),rfl⟩
  | zero => rw[map_zero];exact (sourceTensorShell p L _).zero_mem
  | add x y _ _ hx hy => rw[map_add];exact (sourceTensorShell p L _).add_mem hx hy
  | smul r x _ hx =>
    change tensorPermutation D p i π t ((r:ℚ_[p]) • x) ∈ _
    rw[map_smul]
    exact (sourceTensorShell p L _).smul_mem r hx

/-- Each tuple uses the SAME native choice whenever its(label,place) factor reappears. -/
def componentAction (e : Choice D p L i) (t : SourceTuple D p i) :
    Tensor D.Kt (.finite p) (places D p i t) ≃ₗ[ℚ_[p]]
      Tensor D.Kt (.finite p) (places D p i (tuplePermutation D p i e.permutation t)) :=
  (ActualSourceInd1TensorAction.tensorAction p L (places D p i t)
    (fun a => e.component a (t a))).trans (tensorPermutation D p i e.permutation t)

/-- The full source Ind1 action on the original WHOLE packet. -/
def action (e : Choice D p L i) : Packet D p i ≃ₗ[ℚ_[p]] Packet D p i :=
  (LinearEquiv.piCongrRight (componentAction D p L i e)).trans
    (LinearEquiv.piCongrLeft ℚ_[p]
      (fun t => Tensor D.Kt (.finite p) (places D p i t))
      (tuplePermutation D p i e.permutation))

/-- The original component map and the whole packet action agree EXACTLY. -/
theorem action_apply (e : Choice D p L i) (x : Packet D p i) (t : SourceTuple D p i) :
    action D p L i e x (tuplePermutation D p i e.permutation t) =
      componentAction D p L i e t (x t) := by
  change (Equiv.piCongrLeft (fun t => Tensor D.Kt (.finite p) (places D p i t))
    (tuplePermutation D p i e.permutation))
    (fun s => componentAction D p L i e s (x s))
    ((tuplePermutation D p i e.permutation) t) = _
  exact Equiv.piCongrLeft_apply_apply _ _ _ t

/-- Every actual full category-class action AND capsule permutation retains the literal source shell. -/
theorem action_shell (e : Choice D p L i) :
    action D p L i e '' shell D p L i ⊆ shell D p L i := by
  rintro _ ⟨x,hx,rfl⟩ t
  obtain ⟨s,rfl⟩ := (tuplePermutation D p i e.permutation).surjective t
  rw[action_apply]
  exact tensorPermutation_shell D p L i e.permutation s
    ⟨ActualSourceInd1TensorAction.tensorAction p L (places D p i s)
      (fun a => e.component a (s a)) (x s),
      ActualSourceInd1TensorAction.tensorAction_shell p L (places D p i s)
        (fun a => e.component a (s a)) ⟨x s,hx s,rfl⟩,rfl⟩

end Iut.SourceFaithful.ActualInitialThetaInd1Packet

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.chosenOver
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.Choice
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.tuplePermutation
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.tensorPermutation
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.tensorPermutation_tprod
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.tensorPermutation_shell
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.componentAction
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.action
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.action_apply
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Packet.action_shell
