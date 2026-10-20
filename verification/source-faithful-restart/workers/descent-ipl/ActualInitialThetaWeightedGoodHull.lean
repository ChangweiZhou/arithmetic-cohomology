import ActualInitialThetaWeightedSupport
import ActualNativeUnramifiedLogShell

/-!
# The ORIGINAL Gaussian/Ind2 hull is integral away from genuine exceptions

This uses the proved native FULL-prequotient-unit shell equality at odd,
unramified completions. All original root choices and all actual additive
Ind2 isometries remain present. No tensor order=maximal-order assertion is
needed: the true region lies in the tensor order and contains1, so its least
holomorphic hull is the maximal order itself.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedGoodHull
open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedSupport
open ActualSourceInd2TensorAction ActualGaussianInd2Hull
open scoped Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)
variable (t : SourceTuple D p i)
include hp

theorem sourceCompletionShell_eq (a : Label D i) :
    sourceCompletionShell p L (places D p i t a) = Metric.closedBall 0 1 := by
  apply ActualNativeUnramifiedLogShell.sourceCompletionShell_eq_integers p L
  · exact p.property.odd_of_ne_two (odd_prime D p QI hp)
  · exact tuple_ramIdx_one D i p QI hp t a

/-- The native tensor shell equals the ACTUAL tensor order at these places. -/
theorem sourceTensorShell_eq_order :
    sourceTensorShell p L (places D p i t) = orderSubmodule p (places D p i t) := by
  classical
  unfold sourceTensorShell orderSubmodule
  apply congrArg (Submodule.span ℤ_[p])
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    choose b hb he using fun j => (a j).property
    refine ⟨fun j => ⟨b j, ?_⟩, ?_⟩
    · have hbj := hb j
      rw [sourceCompletionShell_eq D p L i QI hp t j] at hbj
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbj
    · unfold tprodIntegral
      apply congrArg (PiTensorProduct.tprod ℚ_[p])
      funext j
      exact he j
  · rintro ⟨a, rfl⟩
    refine ⟨fun j => ⟨factorMk p (places D p i t j) (a j).val, ?_⟩, rfl⟩
    refine ⟨(a j).val, ?_, rfl⟩
    rw [sourceCompletionShell_eq D p L i QI hp t j]
    simpa only [Metric.mem_closedBall, dist_zero_right] using (a j).property

/-- Keep the entire original root orbit; every member has native norm1. -/
theorem root_norm_one {a : Label D i}
    {z : (completionAt D.Kt (D.V.sectFin (t a).val))ˣ}
    (hz : z ∈ rootFiber D htwo _) : ‖(z : completionAt D.Kt (D.V.sectFin (t a).val))‖ = 1 := by
  have h := congrArg (fun z : (completionAt D.Kt (D.V.sectFin (t a).val))ˣ =>
    ‖(z : completionAt D.Kt (D.V.sectFin (t a).val))‖) (tuple_root_torsion D htwo i p QI hp t a hz)
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := D.prime.ℓ_prime.ne_zero; change 2 * D.ℓ ≠ 0; exact Nat.mul_ne_zero (by decide) this)).mp h

/-- Actual multiplication by any original Gaussian root preserves the tensor order. -/
theorem nativeGaussianRegion_subset_order :
    nativeGaussianRegion p L D htwo i (places D p i t) ⊆ order p (places D p i t) := by
  rintro x hx
  obtain ⟨a, ⟨z, hz, rfl⟩, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
  have hy' : y ∈ order p (places D p i t) := by
    change y ∈ orderSubmodule p (places D p i t)
    rw [← sourceTensorShell_eq_order D p L i QI hp t]
    exact hy
  apply mul_mem_order p (places D p i t) _ hy'
  apply incl_mem_order p (places D p i t) (distinguished D i)
    (D.V.sectFin (t (distinguished D i)).val) rfl
  rw [norm_pow, root_norm_one D p htwo i QI hp t hz, one_pow]

/-- ALL source Ind2 maps preserve the actual integral order here. -/
theorem region_subset_integral :
    ActualInitialThetaGaussianHull.region D p L htwo i t ⊆ integral p (places D p i t) := by
  rintro x hx
  obtain ⟨e, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  apply order_subset_integral p (places D p i t)
  change tensorAction p L (places D p i t) e y ∈ orderSubmodule p _
  rw [← sourceTensorShell_eq_order D p L i QI hp t]
  apply tensorAction_shell p L (places D p i t) e
  refine ⟨y, ?_, rfl⟩
  rw [sourceTensorShell_eq_order D p L i QI hp t]
  exact nativeGaussianRegion_subset_order D p L htwo i QI hp t hy

omit hp in
/-- Identity source Ind2 is the identity on every ORIGINAL completion. -/
theorem factorAction_identity (a : Label D i) (x : Factor D.Kt p (places D p i t a)) :
    factorAction p L (places D p i t a) 1 x = x := by
  letI : Algebra ℚ_[p] (completionAt D.Kt (finPart D.Kt (places D p i t a))) :=
    padicAlgebra (placesOver D p i t a).out.residueChar_finPart
  let e := completionAlgEquivFactor p (places D p i t a) (placesOver D p i t a).out
  obtain ⟨y, rfl⟩ := e.surjective x
  change factorAction p L (places D p i t a) 1 (factorMk p _ y) = factorMk p _ y
  rw [factorAction_factorMk]
  apply congrArg (factorMk p _)
  letI : Fact (residueChar (finPart D.Kt (places D p i t a)) = p) :=
    ⟨(placesOver D p i t a).out.residueChar_finPart⟩
  apply ActualLocalFieldRealization.completionEmbedding_injective p
    (finPart D.Kt (places D p i t a))
  rw [completionAction_embedding]
  rfl

omit hp in
/-- Tensoring the actual identity maps does not lose the source marking1. -/
theorem tensorAction_identity (x : Tensor D.Kt (.finite p) (places D p i t)) :
    tensorAction p L (places D p i t) (fun _ => 1) x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul]
    change r • PiTensorProduct.congr _ (PiTensorProduct.tprod ℚ_[p] m) = _
    rw [PiTensorProduct.congr_tprod]
    congr 1
    apply congrArg (PiTensorProduct.tprod ℚ_[p])
    funext a
    exact factorAction_identity D p L i t a (m a)
  | add x y hx hy => rw [map_add, hx, hy]

/-- The ORIGINAL Gaussian/root/Ind2 region contains the marked integral1. -/
theorem one_mem_region :
    (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      ActualInitialThetaGaussianHull.region D p L htwo i t := by
  have hone : (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      sourceTensorShell p L (places D p i t) := by
    rw [sourceTensorShell_eq_order D p L i QI hp t]
    exact one_mem_order p _
  have hq : qrootUnit D htwo (finPart D.Kt (places D p i t (distinguished D i))) = 1 :=
    tuple_qroot_one D htwo i p QI hp t (distinguished D i)
  have hg : (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      gaussianRootOrbit D htwo p i (places D p i t) := by
    refine ⟨qrootUnit D htwo _, qroot_mem_rootFiber D htwo _, ?_⟩
    unfold gaussianValue
    rw [hq]
    simp only [Units.val_one, one_pow, map_one]
  have hn : (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      nativeGaussianRegion p L D htwo i (places D p i t) :=
    Set.mem_iUnion₂.mpr ⟨1, hg, ⟨1, hone, one_smul _ _⟩⟩
  change 1 ∈ ind2Images p L (places D p i t) _
  exact Set.mem_iUnion.mpr ⟨fun _ => 1, ⟨1, hn,
    tensorAction_identity D p L i t 1⟩⟩

/-- Leastness identifies the actual ORIGINAL hull, not just an upper bound. -/
theorem hull_eq_integral :
    (ActualInitialThetaGaussianHull.hullUnit D p L htwo i t :
      Tensor D.Kt (.finite p) (places D p i t)) • integral p (places D p i t) =
        integral p (places D p i t) := by
  apply Set.Subset.antisymm
  · have h := ActualInitialThetaGaussianHull.hull_least D p L htwo i t 1
      (by simpa only [Units.val_one, one_smul] using region_subset_integral D p L htwo i QI hp t)
    simpa only [Units.val_one, one_smul] using h
  · have hone := ActualInitialThetaGaussianHull.region_subset_hull D p L htwo i t
      (one_mem_region D p L htwo i QI hp t)
    obtain ⟨y, hy, he⟩ := hone
    intro x hx
    refine ⟨y * x, mul_mem_integral p _ hy hx, ?_⟩
    change (ActualInitialThetaGaussianHull.hullUnit D p L htwo i t :
      Tensor D.Kt (.finite p) (places D p i t)) * (y * x) = x
    change (ActualInitialThetaGaussianHull.hullUnit D p L htwo i t :
      Tensor D.Kt (.finite p) (places D p i t)) * y = 1 at he
    rw [← mul_assoc, he, one_mul]

end Iut.SourceFaithful.ActualInitialThetaWeightedGoodHull
