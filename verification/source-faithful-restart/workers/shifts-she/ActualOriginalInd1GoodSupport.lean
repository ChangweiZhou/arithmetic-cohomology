import ActualInitialThetaWeightedInd1Determinant
import ActualInitialThetaWeightedCofinite

/-!
# Exact onto-shell law for the ORIGINAL full categorical Ind1 action

This is the missing reverse direction of the already constructed action.
It uses the native full-Galois top_lattice IFF, and retains the SAME actual
category class, native lift, correlated factor maps and label permutation.
No category class is replaced by an independent inverse choice. This law
is used only for the original good-prime hull/support application.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalInd1GoodSupport
open NumberField Module Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualLocalFieldRealization
open ActualMonoanalyticIsometries ActualSemilinearNativeLogAction
open ActualSourceInd2TensorAction
open scoped Pointwise

section Factor
variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p) (v : Place F)
variable [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

/-- The SAME native lift preserves the full prequotient log shell in BOTH directions. -/
theorem completionAction_mem_iff (e : ActualSourceInd1TensorAction.FactorChoice p L v)
    (x : completionAt F (finPart F v)) :
    ActualSourceInd1TensorAction.completionAction p L v e x ∈ sourceCompletionShell p L v ↔
      x ∈ sourceCompletionShell p L v := by
  constructor
  · intro hx
    change completionEmbedding p (finPart F v)
      (ActualSourceInd1TensorAction.completionAction p L v e x) ∈
        shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤ at hx
    change completionEmbedding p (finPart F v) x ∈
      shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤
    obtain ⟨y,hy,he⟩ := hx
    refine ⟨e.2.native.linear.symm y,?_,?_⟩
    · exact (top_lattice e.2.native (e.2.native.linear.symm y)).mp
        (by simpa only [LinearEquiv.apply_symm_apply] using hy)
    · apply e.2.native.linear.injective
      rw [map_smul,LinearEquiv.apply_symm_apply,
        ← ActualSourceInd1TensorAction.completionAction_embedding]
      exact he
  · exact ActualSourceInd1TensorAction.completionAction_shell p L v e x

/-- The actual factor quotient is an isomorphism at this ORIGINAL over-p place. -/
theorem factorMk_mem_iff (x : completionAt F (finPart F v)) :
    factorMk p v x ∈ sourceFactorShell p L v ↔ x ∈ sourceCompletionShell p L v := by
  constructor
  · rintro ⟨y,hy,he⟩
    have he' := factorMk_injective p v hv.out he
    simpa only [he'] using hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem factorAction_mem_iff (e : ActualSourceInd1TensorAction.FactorChoice p L v)
    (x : Factor F p v) :
    ActualSourceInd1TensorAction.factorAction p L v e x ∈ sourceFactorShell p L v ↔
      x ∈ sourceFactorShell p L v := by
  obtain ⟨a,rfl⟩ := (completionAlgEquivFactor p v hv.out).surjective x
  change ActualSourceInd1TensorAction.factorAction p L v e (factorMk p v a) ∈
    sourceFactorShell p L v ↔ factorMk p v a ∈ sourceFactorShell p L v
  rw [ActualSourceInd1TensorAction.factorAction_factorMk]
  exact (factorMk_mem_iff p L v _).trans
    ((completionAction_mem_iff p L v e a).trans (factorMk_mem_iff p L v a).symm)

theorem factorAction_symm_mem (e : ActualSourceInd1TensorAction.FactorChoice p L v)
    {x : Factor F p v} (hx : x ∈ sourceFactorShell p L v) :
    (ActualSourceInd1TensorAction.factorAction p L v e).symm x ∈ sourceFactorShell p L v :=
  (factorAction_mem_iff p L v e _).mp (by simpa only [LinearEquiv.apply_symm_apply] using hx)
end Factor

section Tensor
variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)
variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ a, Fact (IsOver F p (c a))]

/-- Invert the actual linear map on the SAME factor-choice tuple; no fresh
choice or arbitrary comparison map is introduced. -/
theorem tensorAction_symm_mem (e : ActualSourceInd1TensorAction.TensorChoices p L c)
    {x : Tensor F (.finite p) c} (hx : x ∈ sourceTensorShell p L c) :
    (ActualSourceInd1TensorAction.tensorAction p L c e).symm x ∈ sourceTensorShell p L c := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    change (PiTensorProduct.congr
      (fun j => ActualSourceInd1TensorAction.factorAction p L (c j) (e j))).symm _ ∈ _
    rw [PiTensorProduct.congr_symm_tprod]
    apply Submodule.subset_span
    exact ⟨fun j => ⟨(ActualSourceInd1TensorAction.factorAction p L (c j) (e j)).symm (a j),
      factorAction_symm_mem p L (c j) (e j) (a j).property⟩,rfl⟩
  | zero => rw [map_zero]; exact (sourceTensorShell p L c).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (sourceTensorShell p L c).add_mem hx hy
  | smul r x _ hx =>
    change (ActualSourceInd1TensorAction.tensorAction p L c e).symm ((r : ℚ_[p]) • x) ∈ _
    rw [map_smul]
    exact (sourceTensorShell p L c).smul_mem r hx

theorem tensorAction_mem_iff (e : ActualSourceInd1TensorAction.TensorChoices p L c)
    (x : Tensor F (.finite p) c) :
    ActualSourceInd1TensorAction.tensorAction p L c e x ∈ sourceTensorShell p L c ↔
      x ∈ sourceTensorShell p L c := by
  constructor
  · intro hx
    simpa only [LinearEquiv.symm_apply_apply] using tensorAction_symm_mem p L c e hx
  · intro hx
    exact ActualSourceInd1TensorAction.tensorAction_shell p L c e ⟨x,hx,rfl⟩
end Tensor

open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaInd1Packet
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (i : GaussianLabel D)

/-- The inverse of the SAME true tensor reindexing respects the exact source
factor shells. This is not an action only on the finite label set. -/
theorem tensorPermutation_symm_mem (π : Label D i ≃ Label D i) (t : SourceTuple D p i)
    {x : Tensor D.Kt (.finite p) (places D p i (tuplePermutation D p i π t))}
    (hx : x ∈ sourceTensorShell p L (places D p i (tuplePermutation D p i π t))) :
    (tensorPermutation D p i π t).symm x ∈ sourceTensorShell p L (places D p i t) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    let b : ∀ j : Label D i, sourceFactorShell p L (places D p i t j) :=
      (Equiv.piCongrLeft'
        (fun j : Label D i => ↥(sourceFactorShell p L (places D p i t j))) π).symm a
    have he : tensorPermutation D p i π t
        (PiTensorProduct.tprod ℚ_[p] (fun j => (b j).val)) =
      PiTensorProduct.tprod ℚ_[p] (fun j => (a j).val) := by
      rw [tensorPermutation_tprod]
      apply congrArg (PiTensorProduct.tprod ℚ_[p])
      funext j
      exact congrArg Subtype.val (Equiv.piCongrLeft'_symm_apply_apply
        (fun k : Label D i => ↥(sourceFactorShell p L (places D p i t k))) π a j)
    change (tensorPermutation D p i π t).symm
      (PiTensorProduct.tprod ℚ_[p] (fun j => (a j).val)) ∈ _
    rw [← he,LinearEquiv.symm_apply_apply]
    exact Submodule.subset_span ⟨b,rfl⟩
  | zero => rw [map_zero]; exact (sourceTensorShell p L _).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (sourceTensorShell p L _).add_mem hx hy
  | smul r x _ hx =>
    change (tensorPermutation D p i π t).symm ((r : ℚ_[p]) • x) ∈ _
    rw [map_smul]
    exact (sourceTensorShell p L _).smul_mem r hx

theorem componentAction_mem_iff (e : Choice D p L i) (t : SourceTuple D p i)
    (x : Tensor D.Kt (.finite p) (places D p i t)) :
    componentAction D p L i e t x ∈
        sourceTensorShell p L (places D p i (tuplePermutation D p i e.permutation t)) ↔
      x ∈ sourceTensorShell p L (places D p i t) := by
  constructor
  · intro hx
    have hr := tensorPermutation_symm_mem D p L i e.permutation t hx
    change (tensorPermutation D p i e.permutation t).symm
      (tensorPermutation D p i e.permutation t
        (ActualSourceInd1TensorAction.tensorAction p L (places D p i t)
          (fun a => e.component a (t a)) x)) ∈ _ at hr
    rw [LinearEquiv.symm_apply_apply] at hr
    exact (tensorAction_mem_iff p L (places D p i t) (fun a => e.component a (t a)) x).mp hr
  · intro hx
    exact tensorPermutation_shell D p L i e.permutation t
      ⟨_,ActualSourceInd1TensorAction.tensorAction_shell p L (places D p i t)
        (fun a => e.component a (t a)) ⟨x,hx,rfl⟩,rfl⟩

/-- ONTO the literal WHOLE original packet shell, with exactly the same
source category classes, lift fibers, correlations and capsule permutation. -/
theorem packetAction_shell_eq (e : Choice D p L i) :
    ActualInitialThetaInd1Packet.action D p L i e '' shell D p L i = shell D p L i := by
  apply Set.Subset.antisymm
  · exact ActualInitialThetaInd1Packet.action_shell D p L i e
  · intro y hy
    refine ⟨(ActualInitialThetaInd1Packet.action D p L i e).symm y,?_,
      LinearEquiv.apply_symm_apply _ y⟩
    intro t
    apply (componentAction_mem_iff D p L i e t _).mp
    rw [← ActualInitialThetaInd1Packet.action_apply,LinearEquiv.apply_symm_apply]
    exact hy _

/-- The exact original FULL procession binding inherits the onto law. -/
theorem processionAction_shell_eq (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (E : ActualInitialThetaWeightedInd1.Choices D logs) :
    ActualInitialThetaInd1Binding.action D logs E p i '' shell D p (logs p) i =
      shell D p (logs p) i :=
  packetAction_shell_eq D p (logs p) i (ActualInitialThetaInd1Binding.packetChoice D logs E p i)

namespace GoodPrime
local instance tupleOver (t : SourceTuple D p i) (a : Label D i) :
    Fact (IsOver D.Kt p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t a)) :=
  placesOver D p i t a

open ActualInitialThetaWeightedSupport ActualInitialThetaWeightedGoodHull
open ActualSourceInd2Family
variable (htwo : Iut.TwoTorsionRational D) (QI : Iut.QPilotInputs D)
variable (hp : (p : ℕ) ∉ exceptionalChars D QI)
include hp

/-- Every original chosen Gaussian factor is1 at this genuine good prime. -/
theorem chosen_gaussianSection_one : gaussianSection D p i htwo (chosenRoots D p htwo) = 1 := by
  funext t
  change gaussianValue D p i (places D p i t)
    (qrootUnit D htwo (D.V.sectFin (t (distinguished D i)).val)) = 1
  rw [tuple_qroot_one D htwo i p QI hp t (distinguished D i)]
  simp only [gaussianValue,Units.val_one,one_pow,map_one]

/-- Good-prime equality of the SAME correlated whole original root/Ind2
family with the literal native shell; no independent tuple choices substitute. -/
theorem correlated_region_eq_shell :
    ActualInitialThetaWeightedCorrelated.region D p L htwo i = shell D p L i := by
  apply Set.Subset.antisymm
  · intro x hx t
    have hc := ActualInitialThetaWeightedCorrelated.component_mem D p L htwo i hx t
    obtain ⟨e,y,hy,he⟩ := Set.mem_iUnion.mp hc
    rw [← he]
    apply ActualSourceInd2TensorAction.tensorAction_shell p L (places D p i t) e
    refine ⟨y,?_,rfl⟩
    have hy' := nativeGaussianRegion_subset_order D p L htwo i QI hp t hy
    change y ∈ orderSubmodule p (places D p i t) at hy'
    rw [← sourceTensorShell_eq_order D p L i QI hp t] at hy'
    exact hy'
  · intro x hx
    refine ⟨chosenRoots D p htwo,fun _ _ => 1,x,hx,?_⟩
    rw [chosen_gaussianSection_one D p i htwo QI hp,one_mul]
    funext t
    exact (tensorAction_identity D p L i t (x t)).symm

/-- ALL full source category classes/lifts/permutations preserve this SAME
whole good-prime region exactly, using the already accepted reconstruction
input only for nonemptiness of the full original choice type. -/
theorem ind1_region_eq_shell (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) :
    ActualInitialThetaWeightedInd1.region D logs p htwo i = shell D p (logs p) i := by
  change (⋃ E : ActualInitialThetaWeightedInd1.Choices D logs,
    ActualInitialThetaInd1Binding.action D logs E p i ''
      ActualInitialThetaWeightedCorrelated.region D p (logs p) htwo i) = _
  rw [correlated_region_eq_shell D p (logs p) i htwo QI hp]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
    rw [processionAction_shell_eq] at hx
    exact hx
  · intro x hx
    obtain ⟨E⟩ := ActualInitialThetaWeightedInd1.choices_nonempty D logs R
    apply Set.mem_iUnion.mpr
    refine ⟨E,?_⟩
    rw [processionAction_shell_eq]
    exact hx

/-- Exact original source-tuple projection of the full Ind1 family. -/
theorem component_eq_sourceShell (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    ActualInitialThetaWeightedInd1.componentRegion D logs p htwo i t =
      (sourceTensorShell p (logs p)
        (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) :
          Set (Tensor D.Kt (.finite p)
            (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t))) := by
  rw [ActualInitialThetaWeightedInd1.componentRegion,ind1_region_eq_shell D p i htwo QI hp logs R]
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact hy t
  · intro x hx
    exact ⟨ActualInitialThetaWeightedCorrelated.extendShell D p i t x,
      ActualInitialThetaWeightedCorrelated.extendShell_mem D p (logs p) i t x hx,
      ActualInitialThetaWeightedCorrelated.extendShell_at D p i t x⟩

theorem component_subset_integral (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    ActualInitialThetaWeightedInd1.componentRegion D logs p htwo i t ⊆
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  rw [component_eq_sourceShell D p i htwo QI hp logs R t]
  have he := sourceTensorShell_eq_order D p (logs p) i QI hp t
  simp only [places] at he
  rw [he]
  exact order_subset_integral p _

theorem one_mem_component (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    (1 : Tensor D.Kt (.finite p)
      (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t)) ∈
      ActualInitialThetaWeightedInd1.componentRegion D logs p htwo i t := by
  rw [component_eq_sourceShell D p i htwo QI hp logs R t]
  have he := sourceTensorShell_eq_order D p (logs p) i QI hp t
  simp only [places] at he
  rw [he]
  exact one_mem_order p _

/-- The ACTUAL least hull of the entire original full categorical Ind1
component equals the maximal order at every genuine good prime. -/
theorem hull_eq_integral (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (t : SourceTuple D p i) :
    (ActualInitialThetaWeightedInd1.hullUnit D logs p htwo i R t).val •
        integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) =
      integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  apply Set.Subset.antisymm
  · have h := ActualInitialThetaWeightedInd1.hull_least D logs p htwo i R t 1
      (by simpa only [Units.val_one,one_smul] using
        component_subset_integral D p i htwo QI hp logs R t)
    simpa only [Units.val_one,one_smul] using h
  · have hone := ActualInitialThetaWeightedInd1.component_subset_hull D logs p htwo i R t
      (one_mem_component D p i htwo QI hp logs R t)
    obtain ⟨y,hy,he⟩ := hone
    intro x hx
    refine ⟨y * x,mul_mem_integral p _ hy hx,?_⟩
    change (ActualInitialThetaWeightedInd1.hullUnit D logs p htwo i R t).val * (y * x) = x
    change (ActualInitialThetaWeightedInd1.hullUnit D logs p htwo i R t).val * y = 1 at he
    rw [← mul_assoc,he,one_mul]
end GoodPrime

section Weighted
open ActualInitialThetaWeightedSupport ActualInitialThetaWeightedDeterminant
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩

include hp in
/-- Every original full-Ind1 block has actual native determinant norm1 off
its proved exception set, by the proved new least hull and old arithmetic lemma. -/
theorem block_norm (w : ModFiber D p) (tail : Tail D p i) :
    ‖(ActualHullFrobenioidObject.ambientCoefficient p
      (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
      (ActualInitialThetaWeightedInd1Determinant.blockHull D logs htwo i R p w tail) :
        PadicAlgCl p)‖ = 1 :=
  ActualInitialThetaWeightedCofinite.coefficient_norm_one p _ _ _
    (GoodPrime.hull_eq_integral D p i htwo QI hp logs R _)

include hp in
theorem weighted_norm (w : ModFiber D p) :
    ‖(ActualInitialThetaWeightedInd1Determinant.ambientCoefficient D logs htwo i R p w :
      PadicAlgCl p)‖ = 1 := by
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (↑(∏ tail : Tail D p i,
      ActualInitialThetaWeightedInd1Determinant.blockCoefficient D logs htwo i R p w tail ^
        weight D p i w tail))‖ = 1
  simp only [Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,map_pow,norm_prod,norm_pow]
  apply Finset.prod_eq_one
  intro tail _
  have h := block_norm D p i logs htwo R QI hp w tail
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (ActualInitialThetaWeightedInd1Determinant.blockCoefficient D logs htwo i R p w tail :
      NativeField D p w)‖ = 1 at h
  rw [h,one_pow]

include hp in
theorem weighted_divisor_zero (w : ModFiber D p) :
    ActualInitialThetaWeightedInd1Determinant.divisor D logs htwo i R p w = 0 := by
  apply Subtype.ext
  change -(-Real.logb (p : ℝ)
    ‖(ActualInitialThetaWeightedInd1Determinant.ambientCoefficient D logs htwo i R p w :
      PadicAlgCl p)‖) = 0
  rw [weighted_norm D p i logs htwo R QI hp w,Real.logb_one,neg_zero,neg_zero]
end Weighted

/-- Every ORIGINAL full-Ind1 finite object has zero divisor away from the
proved original bad/ramified/2 set; there is no support premise. -/
theorem allFinite_divisor_zero
    (D : Iut.InitialThetaData AG TG) (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (QI : Iut.QPilotInputs D)
    (w : FinitePlace (ModField D))
    (hw : residueChar w ∉ ActualInitialThetaWeightedSupport.exceptionalChars D QI) :
    (ActualInitialThetaWeightedInd1Determinant.allFiniteObject D logs htwo i R w).α = 0 :=
  weighted_divisor_zero D (ActualNonarchGlobalCollection.placePrime w) i logs htwo R QI hw ⟨w,rfl⟩

/-- Finite support DERIVED for the SAME original full categorical Ind1
weighted determinant family, at every original finite place. -/
theorem allFinite_support
    (D : Iut.InitialThetaData AG TG) (logs : ∀ p : Nat.Primes, NativeLogarithm p)
    (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs) (QI : Iut.QPilotInputs D) :
    {w : FinitePlace (ModField D) |
      ((ActualInitialThetaWeightedInd1Determinant.allFiniteObject D logs htwo i R w).α : ℝ) ≠
        0}.Finite := by
  apply (ActualInitialThetaWeightedSupport.exceptionalPlaces_finite D QI).subset
  intro w hw
  by_contra hgood
  apply hw
  rw [allFinite_divisor_zero D logs htwo i R QI w hgood]
  rfl

end Iut.SourceFaithful.ActualOriginalInd1GoodSupport
