module

public import RequestProject.Archimedean.WentworthLogPolarRadialMass
public import RequestProject.Archimedean.WentworthCollarL2Estimate
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# Radial-average anchor for one genuine smooth circle trace

This is the missing complement to the already constructed bounded
two-circle trace differences. Averaging over an inner annulus fixes the
constant/zero-frequency ambiguity and controls ONE actual boundary trace
using the literal Cartesian L² mass plus literal Cartesian Dirichlet energy.
Both angular and radial integrations have their original normalizations.

The result concerns the original real smooth Cartesian field, not an
invented boundary operator or a stipulated Sobolev trace map.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- Squared Haar-L² norm of the true smooth radial trace, written as the
literal angular squared mass with the exact factor 1/(2π). -/
theorem roundDiskTrace_norm_sq_eq_angular_sq_mass
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    ‖roundDiskTrace u hu t‖ ^ 2 =
      (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2) := by
  rw [roundDiskTrace, boundaryTrace_norm_sq]
  unfold boundaryMass
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-- The true circle-trace squared norm is continuous in logarithmic
radius, deduced from the original smooth Cartesian field and the
continuous parametric angular integral, not an assumed trace continuity. -/
theorem continuous_roundDiskTrace_norm_sq
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) :
    Continuous (fun t : ℝ => ‖roundDiskTrace u hu t‖ ^ 2) := by
  have hMass : Continuous (fun p : Plane => (logPullback u p) ^ 2) :=
    ((contDiff_logPullback hu).continuous.pow 2)
  have hAvg : Continuous (fun t : ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ : ℝ => (logPullback u (t, θ)) ^ 2)
      hMass 0 (2 * Real.pi)
  have heq :
      (fun t : ℝ => ‖roundDiskTrace u hu t‖ ^ 2) =
      (fun t : ℝ => (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) :=
    funext (roundDiskTrace_norm_sq_eq_angular_sq_mass u hu)
  rw [heq]
  exact continuous_const.mul hAvg

/-- Shrinking the inner Euclidean radius shrinks the actual annulus.
This is the literal radius condition in the same Cartesian coordinates. -/
theorem roundAnnulus_inner_mono {a t b : ℝ} (hat : a ≤ t) :
    roundAnnulus t b ⊆ roundAnnulus a b := by
  rintro z ⟨hz₁, hz₂⟩
  exact ⟨(Real.exp_le_exp.mpr hat).trans hz₁, hz₂⟩

/-- Nonnegative actual smooth Cartesian energy on a smaller annulus
is at most that on the enclosing annulus with the same outer radius. -/
theorem integral_roundAnnulus_energy_inner_mono
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a t b : ℝ) (hat : a ≤ t) :
    (∫ z in roundAnnulus t b, energy u z) ≤
      ∫ z in roundAnnulus a b, energy u z := by
  have hint : IntegrableOn (energy u) (roundAnnulus a b) :=
    ((continuous_energy hu).continuousOn.integrableOn_compact
      (isCompact_roundDisk b)).mono_set (fun z hz => hz.2)
  exact setIntegral_mono_set hint
    (ae_of_all _ (fun z => energy_nonneg u z))
    (ae_of_all _ (fun z hz => roundAnnulus_inner_mono hat hz))

/-- The true smooth outer trace is controlled by averaging the squared
original inner traces and a fixed physical annulus energy. The outer
radius is b and the averaging interval [a,c] lies strictly inside. -/
theorem roundDiskTrace_radial_average_energy_bound
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a c b : ℝ) (hac : a < c) (hcb : c < b) :
    (c - a) * ‖roundDiskTrace u hu b‖ ^ 2 ≤
      2 * (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2) +
        ((c - a) * (2 * (2 * Real.pi)⁻¹ *
          ((b - a) * (∫ z in roundAnnulus a b, energy u z)))) := by
  let E : ℝ := ∫ z in roundAnnulus a b, energy u z
  let K : ℝ := 2 * (2 * Real.pi)⁻¹ * ((b - a) * E)
  have hNonneg : 0 ≤ E :=
    setIntegral_nonneg (measurableSet_roundAnnulus a b)
      (fun z _ => energy_nonneg u z)
  have hC : Continuous (fun t : ℝ => ‖roundDiskTrace u hu t‖ ^ 2) :=
    continuous_roundDiskTrace_norm_sq u hu
  have hpoint (t : ℝ) (ht : t ∈ Icc a c) :
      ‖roundDiskTrace u hu b‖ ^ 2 ≤
        2 * ‖roundDiskTrace u hu t‖ ^ 2 + K := by
    have htb : t < b := lt_of_le_of_lt ht.2 hcb
    have hΔ := roundDiskTrace_sub_norm_sq_le_annulusEnergy
      u hu t b htb
    have htE : 0 ≤ ∫ z in roundAnnulus t b, energy u z :=
      setIntegral_nonneg (measurableSet_roundAnnulus t b)
        (fun z _ => energy_nonneg u z)
    have hEMono := integral_roundAnnulus_energy_inner_mono
      u hu a t b ht.1
    have hlen : b - t ≤ b - a := by linarith [ht.1]
    have hProduct :
        (b - t) * (∫ z in roundAnnulus t b, energy u z) ≤
          (b - a) * E := by
      calc
        (b - t) * (∫ z in roundAnnulus t b, energy u z) ≤
            (b - a) * (∫ z in roundAnnulus t b, energy u z) :=
          mul_le_mul_of_nonneg_right hlen htE
        _ ≤ (b - a) * E :=
          mul_le_mul_of_nonneg_left hEMono (by linarith [ht.1])
    have hΔBound :
        ‖roundDiskTrace u hu b - roundDiskTrace u hu t‖ ^ 2 ≤
          (2 * Real.pi)⁻¹ * ((b - a) * E) :=
      hΔ.trans (mul_le_mul_of_nonneg_left hProduct (by positivity))
    have htriangle :
        ‖roundDiskTrace u hu b‖ ≤
          ‖roundDiskTrace u hu t‖ +
            ‖roundDiskTrace u hu b - roundDiskTrace u hu t‖ := by
      have heq :
          roundDiskTrace u hu b =
            roundDiskTrace u hu t +
              (roundDiskTrace u hu b - roundDiskTrace u hu t) := by abel
      calc
        ‖roundDiskTrace u hu b‖ =
            ‖roundDiskTrace u hu t +
              (roundDiskTrace u hu b - roundDiskTrace u hu t)‖ :=
          congrArg norm heq
        _ ≤ _ := norm_add_le _ _
    have hsum :
        ‖roundDiskTrace u hu b‖ ^ 2 ≤
          2 * ‖roundDiskTrace u hu t‖ ^ 2 +
            2 * ‖roundDiskTrace u hu b - roundDiskTrace u hu t‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htriangle
      nlinarith [sq_nonneg (‖roundDiskTrace u hu t‖ -
        ‖roundDiskTrace u hu b - roundDiskTrace u hu t‖)]
    calc
      _ ≤ 2 * ‖roundDiskTrace u hu t‖ ^ 2 +
            2 * ‖roundDiskTrace u hu b - roundDiskTrace u hu t‖ ^ 2 := hsum
      _ ≤ 2 * ‖roundDiskTrace u hu t‖ ^ 2 + K := by
        dsimp [K]
        have htwo := mul_le_mul_of_nonneg_left hΔBound
          (show (0 : ℝ) ≤ 2 by norm_num)
        nlinarith only [htwo]
  have hconst : IntervalIntegrable (fun _ : ℝ =>
      ‖roundDiskTrace u hu b‖ ^ 2) volume a c := intervalIntegrable_const
  have hvar : IntervalIntegrable (fun t : ℝ =>
      2 * ‖roundDiskTrace u hu t‖ ^ 2) volume a c :=
    (continuous_const.mul hC).intervalIntegrable a c
  have hK : IntervalIntegrable (fun _ : ℝ => K) volume a c :=
    intervalIntegrable_const
  have hmono :
      (∫ t in a..c, ‖roundDiskTrace u hu b‖ ^ 2) ≤
        ∫ t in a..c, 2 * ‖roundDiskTrace u hu t‖ ^ 2 + K :=
    intervalIntegral.integral_mono_on hac.le hconst (hvar.add hK) hpoint
  calc
    (c - a) * ‖roundDiskTrace u hu b‖ ^ 2 =
        ∫ t in a..c, ‖roundDiskTrace u hu b‖ ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
    _ ≤ ∫ t in a..c, 2 * ‖roundDiskTrace u hu t‖ ^ 2 + K := hmono
    _ = 2 * (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2) +
          ((c - a) * (2 * (2 * Real.pi)⁻¹ *
            ((b - a) * (∫ z in roundAnnulus a b, energy u z)))) := by
      rw [intervalIntegral.integral_add hvar hK,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      dsimp only [K, E]
      simp only [smul_eq_mul]

/-- The averaged actual squared Haar-L² trace is controlled by the
physical Euclidean annulus real mass, keeping the polar Jacobian. -/
theorem roundDiskTrace_radial_average_mass_bound
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a c : ℝ) (hac : a ≤ c) :
    Real.exp (2 * a) *
      (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2) ≤
        (2 * Real.pi)⁻¹ *
          (∫ z in roundAnnulus a c, (u z) ^ 2) := by
  have hMass := logPullback_unweighted_sq_mass_bound
    u hu a c hac
  have hEq :
      (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2) =
        (2 * Real.pi)⁻¹ *
          (∫ t in a..c, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (logPullback u (t, θ)) ^ 2) := by
    calc
      _ = ∫ t in a..c, (2 * Real.pi)⁻¹ *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (logPullback u (t, θ)) ^ 2) := by
          apply intervalIntegral.integral_congr
          intro t _
          exact roundDiskTrace_norm_sq_eq_angular_sq_mass u hu t
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [hEq]
  calc
    Real.exp (2 * a) *
        ((2 * Real.pi)⁻¹ * (∫ t in a..c, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) =
      (2 * Real.pi)⁻¹ * (Real.exp (2 * a) *
        (∫ t in a..c, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) := by ring
    _ ≤ (2 * Real.pi)⁻¹ *
        (∫ z in roundAnnulus a c, (u z) ^ 2) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)

/-- The complete smooth absolute-circle trace anchor. Unlike a
difference estimate, it controls the constant Fourier mode through
actual Cartesian annulus mass. No harmonicity, zero mean or DtN is used. -/
theorem roundDiskTrace_radial_mass_energy_anchor
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a c b : ℝ) (hac : a < c) (hcb : c < b) :
    Real.exp (2 * a) * ((c - a) * ‖roundDiskTrace u hu b‖ ^ 2) ≤
      2 * (2 * Real.pi)⁻¹ *
        (∫ z in roundAnnulus a c, (u z) ^ 2) +
        Real.exp (2 * a) * ((c - a) *
          (2 * (2 * Real.pi)⁻¹ * ((b - a) *
            (∫ z in roundAnnulus a b, energy u z)))) := by
  have hAvg :=
    roundDiskTrace_radial_average_energy_bound u hu a c b hac hcb
  have hMass :=
    roundDiskTrace_radial_average_mass_bound u hu a c hac.le
  have hMul := mul_le_mul_of_nonneg_left hAvg (Real.exp_pos (2 * a)).le
  calc
    Real.exp (2 * a) * ((c - a) * ‖roundDiskTrace u hu b‖ ^ 2) ≤
      Real.exp (2 * a) *
        (2 * (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2) +
          (c - a) * (2 * (2 * Real.pi)⁻¹ *
            ((b - a) * (∫ z in roundAnnulus a b, energy u z)))) := hMul
    _ = 2 * (Real.exp (2 * a) *
        (∫ t in a..c, ‖roundDiskTrace u hu t‖ ^ 2)) +
        Real.exp (2 * a) * ((c - a) *
          (2 * (2 * Real.pi)⁻¹ * ((b - a) *
            (∫ z in roundAnnulus a b, energy u z)))) := by ring
    _ ≤ 2 * (2 * Real.pi)⁻¹ *
        (∫ z in roundAnnulus a c, (u z) ^ 2) +
        Real.exp (2 * a) * ((c - a) *
          (2 * (2 * Real.pi)⁻¹ * ((b - a) *
            (∫ z in roundAnnulus a b, energy u z)))) := by
      have htwo := mul_le_mul_of_nonneg_left hMass
        (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith only [htwo]

end ArithCoh.Archimedean.WentworthCollar
end
