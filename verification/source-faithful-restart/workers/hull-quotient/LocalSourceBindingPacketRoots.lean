import LocalSourceBindingIntegralRoots

/-!
# All original q-structure packet summands retain one integral root mark

The original grouping theorem retains every place tuple. Apply the actual
integral-root lattice equality in each grouped summand, then reconstruct its
original tuple. Thus the FULL existing q-twisted structure packet is independent
of the place-correlated original root family. No Gaussian/Ind2 hull is relabelled
q, and no whole theta-source output or fixed-q containment is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingPacketRoots
open NumberField Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant ActualOriginalQDeterminantStructure
open LocalSourceBindingIntegralRoots
open scoped Pointwise

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

/-- Every original tuple, with its distinguished place and every other
factor retained, has the same actual q-twisted integer lattice. -/
theorem packetComponent_root_independent (r r' : RootChoices D p htwo)
    (s : SourceTuple D p i) :
    (packetUnit D p htwo i r s : Tensor D.Kt (.finite p) (places D p i s)) •
        integral p (places D p i s) =
      (packetUnit D p htwo i r' s : Tensor D.Kt (.finite p) (places D p i s)) •
        integral p (places D p i s) := by
  let w : ModFiber D p := s (ActualInitialThetaGaussianHull.zeroLabel D i)
  let tail : Tail D p i := fun a => s a.succ
  letI : Algebra
      (ActualSelectedFactorStructure.SelectedIntegers p
        (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i))
      (Block D p i w tail) :=
    ActualSelectedFactorStructure.selectedIntegerAlgebra p
      (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
  have h := congrArg
    (SetLike.coe : Submodule _ (Block D p i w tail) → Set (Block D p i w tail))
    (qTensorLattice_root_independent D p htwo w i tail (r w) (r' w))
  rw [grouped_component D p htwo i r w tail,
    grouped_component D p htwo i r' w tail] at h
  let predicate : SourceTuple D p i → Prop := fun a =>
    (packetUnit D p htwo i r a : Tensor D.Kt (.finite p) (places D p i a)) •
        integral p (places D p i a) =
      (packetUnit D p htwo i r' a : Tensor D.Kt (.finite p) (places D p i a)) •
        integral p (places D p i a)
  have hs : tuple D p i w tail = s := tuple_reconstruct D p i s
  exact Eq.mp (congrArg predicate hs) h

/-- The equality is on the existing FULL original q-structure packet, with
ONE root family correlated by each original place throughout its summands. -/
theorem qStructurePacket_root_independent (r r' : RootChoices D p htwo) :
    qStructurePacket D p htwo i r = qStructurePacket D p htwo i r' := by
  ext y
  change (∀ s, y s ∈ (packetUnit D p htwo i r s : _) • integral p (places D p i s)) ↔
    (∀ s, y s ∈ (packetUnit D p htwo i r' s : _) • integral p (places D p i s))
  apply forall_congr'
  intro s
  exact iff_of_eq (congrArg
    (fun T : Set (Tensor D.Kt (.finite p) (places D p i s)) => y s ∈ T)
    (packetComponent_root_independent D p htwo i r r' s))

end Iut.SourceFaithful.LocalSourceBindingPacketRoots

#print axioms Iut.SourceFaithful.LocalSourceBindingPacketRoots.packetComponent_root_independent
#print axioms Iut.SourceFaithful.LocalSourceBindingPacketRoots.qStructurePacket_root_independent
