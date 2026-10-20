import ActualSourceCommonNormalization

/-!
# Positive enlargements and the ORIGINAL Tate-root normalization

These are applications of the derived same M, not a coherent all-log/root
system or a stack-twist trivialization. The actual original Tate parameter
and every chosen original2ell-th root are kept before Ind2 and taking hulls.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceCommonRootNormalization
open NumberField Iut.LocalConstruct
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot
open ActualSourceCommonNormalization

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (i : GaussianLabel D)

theorem enlargement_pos : 0 < enlargement D p i := by
  have ht := commonPower_enlargement D p i
  have hp := uniformM_pos D i
  by_contra h
  have hz : enlargement D p i = 0 := by omega
  rw [hz, mul_zero] at ht
  omega

theorem arch_enlargement_pos : 0 < ActualSourceCommonNormalization.Arch.enlargement D i := by
  have ht := ActualSourceCommonNormalization.Arch.commonPower_enlargement D i
  have hp := uniformM_pos D i
  by_contra h
  have hz : ActualSourceCommonNormalization.Arch.enlargement D i = 0 := by omega
  rw [hz, mul_zero] at ht
  omega

/-- Division retains the ORIGINAL2ell normalization exactly. -/
theorem uniformM_div_root : uniformM D i / (2 * D.ℓ) = (finitePowerBound D i).factorial := by
  have hroot : 0 < 2 * D.ℓ := Nat.mul_pos (by decide) D.prime.ℓ_prime.pos
  change (2 * D.ℓ) * (finitePowerBound D i).factorial / (2 * D.ℓ) = _
  exact Nat.mul_div_right _ hroot

/-- The SAME M-th power of EVERY actual original root is the corresponding
power of the original Tate parameter at its actual bad completion. -/
theorem rootFiber_uniformM_tate (htwo : Iut.TwoTorsionRational D)
    {w : FinitePlace D.Kt} (hw : Iut.IsBadK D w)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    (z : completionAt D.Kt w) ^ uniformM D i =
      ((D.tate.S w hw).t.q : Iut.localCompletion w) ^ (finitePowerBound D i).factorial := by
  change (z : completionAt D.Kt w) ^ ((2 * D.ℓ) * (finitePowerBound D i).factorial) = _
  rw [pow_mul, rootFiber_tate D htwo hw hz]

/-- Exact root-denominator form of the genuine Tate-parameter identity. -/
theorem rootFiber_uniformM_tate_div (htwo : Iut.TwoTorsionRational D)
    {w : FinitePlace D.Kt} (hw : Iut.IsBadK D w)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    (z : completionAt D.Kt w) ^ uniformM D i =
      ((D.tate.S w hw).t.q : Iut.localCompletion w) ^ (uniformM D i / (2 * D.ℓ)) := by
  rw [uniformM_div_root]
  exact rootFiber_uniformM_tate D i htwo hw hz

/-- One positive common power for the ENTIRE original Gaussian procession,
not only one fixed capsule, and still independent of every rational prime. -/
def processionM : ℕ := ∏ j : GaussianLabel D, uniformM D j

theorem processionM_pos : 0 < processionM D :=
  Finset.prod_pos (fun j _ => uniformM_pos D j)

theorem uniformM_dvd_processionM : uniformM D i ∣ processionM D := by
  classical
  exact Finset.dvd_prod_of_mem (fun j : GaussianLabel D => uniformM D j) (Finset.mem_univ i)

theorem rootDenominator_dvd_processionM : 2 * D.ℓ ∣ processionM D := by
  have hlabel : 0 < (D.ℓ - 1) / 2 := by
    have h := D.prime.five_le
    change 5 ≤ D.ℓ at h
    omega
  let j : GaussianLabel D := ⟨0, hlabel⟩
  exact (rootDenominator_dvd_uniformM D j).trans (uniformM_dvd_processionM D j)

theorem commonPower_dvd_processionM :
    ActualInitialThetaWeightedPower.commonPower D p i ∣ processionM D :=
  (commonPower_dvd_uniformM D p i).trans (uniformM_dvd_processionM D i)

theorem arch_commonPower_dvd_processionM :
    ActualSourceCommonNormalization.Arch.commonPower D i ∣ processionM D :=
  (ActualSourceCommonNormalization.Arch.commonPower_dvd_uniformM D i).trans
    (uniformM_dvd_processionM D i)

/-- The source-permitted tensor enlargement for THIS original finite capsule. -/
def processionEnlargement : ℕ :=
  processionM D / ActualInitialThetaWeightedPower.commonPower D p i

def archProcessionEnlargement : ℕ :=
  processionM D / ActualSourceCommonNormalization.Arch.commonPower D i

theorem nativePower_procession (w : ModFiber D p) :
    ActualInitialThetaWeightedPower.selectedDegree D p w *
      (ActualInitialThetaWeightedDeterminant.nativePower D p i w * processionEnlargement D p i) =
        processionM D := by
  rw [← Nat.mul_assoc, ActualInitialThetaWeightedPower.nativePower_common]
  exact Nat.mul_div_cancel' (commonPower_dvd_processionM D p i)

theorem arch_nativePower_procession (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w *
      (ActualSourceCommonNormalization.Arch.nativePower D i w * archProcessionEnlargement D i) =
        processionM D := by
  rw [← Nat.mul_assoc, ActualSourceCommonNormalization.Arch.nativePower_common]
  exact Nat.mul_div_cancel' (arch_commonPower_dvd_processionM D i)

theorem processionEnlargement_pos : 0 < processionEnlargement D p i := by
  have ht := Nat.mul_div_cancel' (commonPower_dvd_processionM D p i)
  have hp := processionM_pos D
  by_contra h
  have hz : processionEnlargement D p i = 0 := by omega
  change ActualInitialThetaWeightedPower.commonPower D p i * processionEnlargement D p i = _ at ht
  rw [hz, mul_zero] at ht
  omega

theorem archProcessionEnlargement_pos : 0 < archProcessionEnlargement D i := by
  have ht := Nat.mul_div_cancel' (arch_commonPower_dvd_processionM D i)
  have hp := processionM_pos D
  by_contra h
  have hz : archProcessionEnlargement D i = 0 := by omega
  change ActualSourceCommonNormalization.Arch.commonPower D i *
    archProcessionEnlargement D i = _ at ht
  rw [hz, mul_zero] at ht
  omega

/-- Root ambiguity is cleared by the SAME integer for ALL original labels. -/
theorem rootFiber_processionM (htwo : Iut.TwoTorsionRational D) (w : FinitePlace D.Kt)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    z ^ processionM D = qrootUnit D htwo w ^ processionM D := by
  obtain ⟨k, hk⟩ := rootDenominator_dvd_processionM D
  calc
    z ^ processionM D = (z ^ (2 * D.ℓ)) ^ k := by rw [hk, pow_mul]
    _ = (qrootUnit D htwo w ^ (2 * D.ℓ)) ^ k := congrArg (fun x => x ^ k) hz
    _ = _ := by
      simpa only [hk] using (pow_mul (qrootUnit D htwo w) (2 * D.ℓ) k).symm

/-- Same original native weighted coefficient, now with the full-procession
common power; no tuple or root choice is replaced by a scalar surrogate. -/
def processionCoefficient (L : ActualTautologicalLogFrobenioid.NativeLogarithm p)
    (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p) :
    (ActualInitialThetaWeightedDeterminant.NativeField D p w)ˣ :=
  ActualInitialThetaWeightedDeterminant.coefficient D p L htwo i w ^
    processionEnlargement D p i

def archProcessionCoefficient (w : InfinitePlace (ModField D)) : ℂˣ :=
  ActualInitialThetaWeightedArchLines.coefficient D i w ^ archProcessionEnlargement D i

theorem processionCoefficient_scalar (L : ActualTautologicalLogFrobenioid.NativeLogarithm p)
    (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)
    (s : (ActualInitialThetaWeightedDeterminant.NativeField D p w)ˣ) :
    ActualInitialThetaWeightedDeterminant.scalarCoefficient D p L htwo i w s ^
        processionEnlargement D p i =
      s ^ (ActualInitialThetaWeightedDeterminant.nativePower D p i w *
          processionEnlargement D p i) * processionCoefficient D p i L htwo w := by
  rw [ActualInitialThetaWeightedDeterminant.coefficient_scalar, mul_pow, ← pow_mul]
  rfl

end Iut.SourceFaithful.ActualSourceCommonRootNormalization
