import ActualInitialThetaWeightedInd1Local
import ActualSourceCommonRootNormalization

/-!
# Apply ONE proved common procession power to the actual original determinant data

III Remark3.9.5(vii)(Ob3) and(ix)(cQ3): a common positive tensor power clears
the actual source degree denominators.  The integer used here is the already
PROVED processionM D, common to every rational prime, Gaussian label and
archimedean place. Finite coefficients are the true selected-field norm
determinants of the derived full-nonarch-Ind1 hulls, raised to the derived
positive enlargement. Arch lines are LITERALLY tensor powers of the already
constructed actual source exterior determinant lines, with their true maps.

Nothing here commutes powers through additive Ind1/Ind2 or hull operations.
The all-log/Ind3 family, arch procession and original q marking remain open.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedInd1Common
open NumberField Module CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedDeterminant
open ActualSourceCommonRootNormalization ActualLocalFieldRealization
open scoped TensorProduct

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (p : Nat.Primes)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩

/-- ACTUAL original native hull determinant, at the proved common tensor power. -/
def coefficient (w : ModFiber D p) : (NativeField D p w)ˣ :=
  ActualInitialThetaWeightedInd1Determinant.coefficient D logs htwo i R p w ^
    processionEnlargement D p i

/-- The original scalar covariance after the permitted tensor enlargement. -/
theorem coefficient_scalar (w : ModFiber D p) (s : (NativeField D p w)ˣ) :
    ActualInitialThetaWeightedInd1Determinant.scalarCoefficient D logs htwo i R p w s ^
        processionEnlargement D p i =
      s ^ (nativePower D p i w * processionEnlargement D p i) *
        coefficient D logs htwo i R p w := by
  rw [ActualInitialThetaWeightedInd1Determinant.coefficient_scalar,mul_pow,← pow_mul]
  rfl

/-- This is ONE source common power across all original primes AND capsule labels. -/
theorem native_exponent (w : ModFiber D p) :
    ActualInitialThetaWeightedPower.selectedDegree D p w *
      (nativePower D p i w * processionEnlargement D p i) = processionM D :=
  nativePower_procession D p i w

/-- Same unit embedded in the original actual local field; no coefficient reassignment. -/
def ambientCoefficient (w : ModFiber D p) : (PadicAlgCl p)ˣ :=
  ActualInitialThetaWeightedInd1Determinant.ambientCoefficient D logs htwo i R p w ^
    processionEnlargement D p i

/-- The common-power ambient coefficient is STILL the image of its native unit. -/
theorem ambientCoefficient_native (w : ModFiber D p) :
    Units.map (completionEmbedding p (D.V.sectFin w.val)).toMonoidHom
      (coefficient D logs htwo i R p w) = ambientCoefficient D logs htwo i R p w := by
  exact map_pow _ _ _

/-- The actual common-power determinant divisor in the full local Galois category. -/
def divisor (w : ModFiber D p) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D logs htwo i R p w)),
    PAdicGalois.gammaQ.neg_mem
      (ord_mem_gammaQ p (ambientCoefficient D logs htwo i R p w))⟩

/-- Its divisor is derived from the original determinant, not numerically calibrated. -/
theorem divisor_power (w : ModFiber D p) :
    (divisor D logs htwo i R p w : ℝ) =
      (processionEnlargement D p i : ℝ) *
        (ActualInitialThetaWeightedInd1Determinant.divisor D logs htwo i R p w : ℝ) := by
  change -PAdicGalois.ord p
    ((processionEnlargement D p i) • Additive.ofMul
      (ActualInitialThetaWeightedInd1Determinant.ambientCoefficient D logs htwo i R p w)) = _
  rw [map_nsmul]
  simp only [nsmul_eq_mul]
  unfold ActualInitialThetaWeightedInd1Determinant.divisor
  ring

def determinantObject (w : ModFiber D p) : PAdicGalois.FrobPf p (localField D p w) :=
  ⟨OrbitObj.top,divisor D logs htwo i R p w⟩

/-- Preserve the ORIGINAL native inverse determinant section, now at the same
proved tensor power, in EACH fixed PREQUOTIENT group. -/
def inverseSection (w : ModFiber D p) (A : ActualInitialThetaWeightedInd1Local.Base D p w) :
    (ActualInitialThetaWeightedInd1Local.Functions D p w).obj A :=
  processionEnlargement D p i •
    ActualInitialThetaWeightedInd1Local.inverseSection D logs htwo i R p w A

theorem inverseSection_pullback (w : ModFiber D p)
    {A B : ActualInitialThetaWeightedInd1Local.Base D p w} (f : A ⟶ B) :
    (ActualInitialThetaWeightedInd1Local.Functions D p w).pb f
      (inverseSection D logs htwo i R p w B) = inverseSection D logs htwo i R p w A := by
  rw [inverseSection,map_nsmul,ActualInitialThetaWeightedInd1Local.inverseSection_pullback]
  rfl

/-- The section's actual divisor is the common-power object used globally. -/
theorem inverseSection_divisor (w : ModFiber D p)
    (A : ActualInitialThetaWeightedInd1Local.Base D p w) :
    (ActualInitialThetaWeightedInd1Local.Divisor D p w).app A
      (inverseSection D logs htwo i R p w A) = divisor D logs htwo i R p w := by
  rw [inverseSection,map_nsmul,ActualInitialThetaWeightedInd1Local.inverseSection_divisor]
  apply Subtype.ext
  change processionEnlargement D p i •
    (ActualInitialThetaWeightedInd1Determinant.divisor D logs htwo i R p w : ℝ) = _
  rw [nsmul_eq_mul]
  exact (divisor_power D logs htwo i R p w).symm

/-- Every original finite place uses its OWN actual original packet. -/
def allFiniteObject (w : FinitePlace (ModField D)) :
    ActualNonarchGlobalCollection.LocalOrdinary D.V.sectFin w :=
  determinantObject D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩

@[simp] theorem allFiniteObject_base (w : FinitePlace (ModField D)) :
    (allFiniteObject D logs htwo i R w).base = OrbitObj.top := rfl

section Arch
open ActualInitialThetaWeightedArchLines

local instance weighted_addCommGroup (w : InfinitePlace (ModField D)) :
    AddCommGroup (WeightedLine D i w) := Module.addCommMonoidToAddCommGroup ℂ

/-- LITERAL tensor power of the original source-weighted EXTERIOR determinant line. -/
abbrev ArchLine (w : InfinitePlace (ModField D)) :=
  ⨂[ℂ] _j : Fin (archProcessionEnlargement D i), WeightedLine D i w

local instance arch_addCommGroup (w : InfinitePlace (ModField D)) :
    AddCommGroup (ArchLine D i w) := Module.addCommMonoidToAddCommGroup ℂ

/-- The coordinate comes from the actual original determinant coordinates on all factors. -/
def archCoordinate (w : InfinitePlace (ModField D)) : ArchLine D i w ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr (fun _j : Fin (archProcessionEnlargement D i) =>
    weightedCoordinate D i w)).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin (archProcessionEnlargement D i)) ℂ).toLinearEquiv

/-- Actual tensor map on the actual enlarged determinant line. -/
def archAction (w : InfinitePlace (ModField D)) : ArchLine D i w ≃ₗ[ℂ] ArchLine D i w :=
  PiTensorProduct.congr (fun _j : Fin (archProcessionEnlargement D i) => weightedAction D i w)

theorem archCoordinate_tprod (w : InfinitePlace (ModField D))
    (m : Fin (archProcessionEnlargement D i) → WeightedLine D i w) :
    archCoordinate D i w (PiTensorProduct.tprod ℂ m) = ∏ j, weightedCoordinate D i w (m j) := by
  change (PiTensorProduct.constantBaseRingEquiv _ ℂ)
    (PiTensorProduct.congr _ (PiTensorProduct.tprod ℂ m)) = _
  rw [PiTensorProduct.congr_tprod,PiTensorProduct.constantBaseRingEquiv_tprod]

/-- The enlarged metric coefficient is calculated from the TRUE tensor action. -/
theorem arch_coordinate_action (w : InfinitePlace (ModField D)) (x : ArchLine D i w) :
    archCoordinate D i w (archAction D i w x) =
      (archProcessionCoefficient D i w : ℂ) * archCoordinate D i w x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    have hm : archCoordinate D i w (archAction D i w (PiTensorProduct.tprod ℂ m)) =
        (archProcessionCoefficient D i w : ℂ) *
          archCoordinate D i w (PiTensorProduct.tprod ℂ m) := by
      change archCoordinate D i w (PiTensorProduct.congr _ (PiTensorProduct.tprod ℂ m)) = _
      rw [PiTensorProduct.congr_tprod,archCoordinate_tprod,archCoordinate_tprod]
      simp only [weighted_coordinate_action,Finset.prod_mul_distrib,
        archProcessionCoefficient,Units.val_pow_eq_pow_val,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
    rw [(archAction D i w).map_smul,(archCoordinate D i w).map_smul,
      hm,(archCoordinate D i w).map_smul]
    change r * ((archProcessionCoefficient D i w : ℂ) * _) =
      (archProcessionCoefficient D i w : ℂ) * (r * _)
    ring
  | add x y hx hy =>
    rw [(archAction D i w).map_add,(archCoordinate D i w).map_add,
      hx,hy,(archCoordinate D i w).map_add,mul_add]

local instance arch_finite (w : InfinitePlace (ModField D)) : Module.Finite ℂ (ArchLine D i w) :=
  Module.Finite.equiv (archCoordinate D i w).symm
set_option synthInstance.maxHeartbeats 100000 in
-- The literal nested exterior-line tensor has many algebraic instance paths.
local instance arch_normedGroup (w : InfinitePlace (ModField D)) :
    NormedAddCommGroup (ArchLine D i w) :=
  NormedAddCommGroup.induced (ArchLine D i w) ℂ
    (archCoordinate D i w).toAddEquiv.toAddMonoidHom (archCoordinate D i w).injective
local instance arch_normedSpace (w : InfinitePlace (ModField D)) :
    NormedSpace ℂ (ArchLine D i w) :=
  NormedSpace.induced ℂ (ArchLine D i w) ℂ (archCoordinate D i w).toLinearMap

/-- The actual enlarged determinant equals the retained native coefficient power. -/
theorem arch_determinant (w : InfinitePlace (ModField D)) :
    LinearMap.det (archAction D i w).toLinearMap = (archProcessionCoefficient D i w : ℂ) := by
  have hconj : (archCoordinate D i w).toLinearMap ∘ₗ
      (archAction D i w).toLinearMap ∘ₗ (archCoordinate D i w).symm.toLinearMap =
      LinearMap.mulLeft ℂ (archProcessionCoefficient D i w : ℂ) := by
    apply LinearMap.ext
    intro z
    change archCoordinate D i w (archAction D i w ((archCoordinate D i w).symm z)) = _
    rw [arch_coordinate_action,LinearEquiv.apply_symm_apply]
    rfl
  have h := LinearMap.det_conj (archAction D i w).toLinearMap (archCoordinate D i w)
  rw [hconj,LinearMap.det_mulLeft] at h
  exact h.symm

theorem arch_coefficient_norm_gt_one (w : InfinitePlace (ModField D)) :
    1 < ‖(archProcessionCoefficient D i w : ℂ)‖ := by
  rw [archProcessionCoefficient,Units.val_pow_eq_pow_val,norm_pow]
  exact one_lt_pow₀ (coefficient_norm_gt_one D i w) (archProcessionEnlargement_pos D i).ne'

end Arch
end Iut.SourceFaithful.ActualInitialThetaWeightedInd1Common
