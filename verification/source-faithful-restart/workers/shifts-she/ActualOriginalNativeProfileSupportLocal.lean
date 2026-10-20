import ActualInitialThetaNativeProfileHull
import ActualOriginalInd1GoodSupport

/-!
# Good-prime support for the ACTUAL full native mu_(2ell) profile

Every original label/place branch is retained BEFORE additive Ind2. At the
proved ordinary good primes, all original root and branch coefficients have
native norm1 and multiplication preserves the literal tensor order. Only THEN
is source-shell preservation under the full additive Ind2 applied. No
multiplication/Ind2 commutation or equality with the old root-only family.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalNativeProfileSupportLocal
open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedSupport
open ActualInitialThetaWeightedGoodHull ActualSourceInd2TensorAction
open scoped Pointwise
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)
variable (t : SourceTuple D p i)

/-- EVERY original native 2ell branch has norm1; no branch is discarded. -/
theorem branch_norm_one (b : ActualInitialThetaNativeProfileHull.Branch D p i t) :
    ‖(b.val : ActualInitialThetaNativeProfileHull.CoefficientField D p i t)‖ = 1 := by
  have h := congrArg
    (fun a : (ActualInitialThetaNativeProfileHull.CoefficientField D p i t)ˣ =>
      ‖(a : ActualInitialThetaNativeProfileHull.CoefficientField D p i t)‖)
    ((mem_rootsOfUnity (2*D.ℓ) _).mp b.property)
  simp only [Units.val_pow_eq_pow_val,norm_pow,Units.val_one,norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (by have h := D.prime.five_le; change 2*D.prime.ℓ ≠ 0; omega)).mp h

include hp in
/-- Actual native branch times Gaussian coefficient, before every additive operation. -/
theorem coefficient_norm_one
    (z : rootFiber D htwo (finPart D.Kt (places D p i t (distinguished D i))))
    (b : ActualInitialThetaNativeProfileHull.Branch D p i t) :
    ‖((b.val * z.val^((i.val+1)^2) :
      (ActualInitialThetaNativeProfileHull.CoefficientField D p i t)ˣ) :
      ActualInitialThetaNativeProfileHull.CoefficientField D p i t)‖ = 1 := by
  rw [Units.val_mul,Units.val_pow_eq_pow_val,norm_mul,norm_pow,
    branch_norm_one D p i t b,root_norm_one D p htwo i QI hp t z.property,one_pow,mul_one]

include hp in
/-- The FULL original coefficient is in the actual tensor order. -/
theorem coefficient_mem_order
    (z : rootFiber D htwo (finPart D.Kt (places D p i t (distinguished D i))))
    (b : ActualInitialThetaNativeProfileHull.Branch D p i t) :
    (ActualInitialThetaNativeProfileHull.coefficientUnit D p htwo i t z b).val ∈
      order p (places D p i t) := by
  apply incl_mem_order p (places D p i t) (distinguished D i)
    (D.V.sectFin (t (distinguished D i)).val) rfl
  exact (coefficient_norm_one D p htwo i QI hp t z b).le

include hp in
/-- Multiplication by EVERY original branch occurs in the tensor order BEFORE Ind2. -/
theorem nativeRegion_subset_order :
    ActualInitialThetaNativeProfileHull.nativeRegion D p L htwo i t ⊆
      order p (places D p i t) := by
  rintro x hx
  obtain ⟨a,⟨⟨z,b⟩,rfl⟩,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
  have hy' : y ∈ order p (places D p i t) := by
    change y ∈ orderSubmodule p (places D p i t)
    rw [← sourceTensorShell_eq_order D p L i QI hp t]
    exact hy
  exact mul_mem_order p (places D p i t)
    (coefficient_mem_order D p htwo i QI hp t z b) hy'

include hp in
/-- ALL additive Ind2 maps preserve the literal shell AFTER full native multiplication. -/
theorem region_subset_shell :
    ActualInitialThetaNativeProfileHull.region D p L htwo i t ⊆
      sourceTensorShell p L (places D p i t) := by
  rintro x hx
  obtain ⟨e,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  apply tensorAction_shell p L (places D p i t) e
  refine ⟨y,?_,rfl⟩
  rw [sourceTensorShell_eq_order D p L i QI hp t]
  exact nativeRegion_subset_order D p L htwo i QI hp t hy

include hp in
/-- The original chosen qroot and trivial retained branch give the actual coefficient1. -/
theorem chosen_coefficient_one :
    ActualInitialThetaNativeProfileHull.coefficientUnit D p htwo i t
      ⟨qrootUnit D htwo _,qroot_mem_rootFiber D htwo _⟩ 1 = 1 := by
  have hq : qrootUnit D htwo
      (finPart D.Kt (places D p i t (distinguished D i))) = 1 :=
    tuple_qroot_one D htwo i p QI hp t (distinguished D i)
  unfold ActualInitialThetaNativeProfileHull.coefficientUnit
  simp only [hq, Subtype.coe_mk, OneMemClass.coe_one, one_pow, one_mul, map_one]

include hp in
/-- The larger original branch family really contains the marked1. -/
theorem one_mem_region :
    (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      ActualInitialThetaNativeProfileHull.region D p L htwo i t := by
  have hone : (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      sourceTensorShell p L (places D p i t) := by
    rw [sourceTensorShell_eq_order D p L i QI hp t]
    exact one_mem_order p _
  have hc : (1 : Tensor D.Kt (.finite p) (places D p i t)) ∈
      ActualInitialThetaNativeProfileHull.coefficientOrbit D p htwo i t := by
    refine ⟨(⟨qrootUnit D htwo _,qroot_mem_rootFiber D htwo _⟩,1),?_⟩
    exact congrArg Units.val (chosen_coefficient_one D p htwo i QI hp t)
  change 1 ∈ ActualGaussianInd2Hull.ind2Images p L (places D p i t) _
  refine Set.mem_iUnion.mpr ⟨fun _ => 1,1,?_,tensorAction_identity D p L i t 1⟩
  exact Set.mem_iUnion₂.mpr ⟨1,hc,1,hone,one_smul _ _⟩

include hp in
/-- The ACTUAL full native-profile/Ind2 least hull is integral at good primes. -/
theorem local_hull_eq_integral :
    (ActualInitialThetaNativeProfileHull.hullUnit D p L htwo i t).val •
      integral p (places D p i t) = integral p (places D p i t) := by
  have hbound : ActualInitialThetaNativeProfileHull.region D p L htwo i t ⊆
      integral p (places D p i t) := by
    intro x hx
    have hs := region_subset_shell D p L htwo i QI hp t hx
    rw [sourceTensorShell_eq_order D p L i QI hp t] at hs
    exact order_subset_integral p _ hs
  apply Set.Subset.antisymm
  · have h := ActualInitialThetaNativeProfileHull.hull_least D p L htwo i t 1
      (by simpa only [Units.val_one,one_smul] using hbound)
    simpa only [Units.val_one,one_smul] using h
  · have hone := ActualInitialThetaNativeProfileHull.region_subset_hull D p L htwo i t
      (one_mem_region D p L htwo i QI hp t)
    obtain ⟨y,hy,he⟩ := hone
    intro x hx
    refine ⟨y*x,mul_mem_integral p _ hy hx,?_⟩
    change (ActualInitialThetaNativeProfileHull.hullUnit D p L htwo i t).val * (y*x) = x
    change (ActualInitialThetaNativeProfileHull.hullUnit D p L htwo i t).val * y = 1 at he
    rw [← mul_assoc,he,one_mul]

end Iut.SourceFaithful.ActualOriginalNativeProfileSupportLocal
