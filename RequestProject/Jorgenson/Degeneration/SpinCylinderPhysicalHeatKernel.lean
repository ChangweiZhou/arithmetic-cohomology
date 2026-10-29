module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelAction
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalHeat

/-! # Literal kernel for the SAME original metric-weighted spin heat

The normalization uses the already proved original spin-frame metric times
Fermi area density, equal to 2π times the coefficient measure.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

def physicalCylinderFlatClass (u : PhysicalCylinderL2) : CylinderL2 :=
  (physicalCylinder_memLp_flat u).toLp u

theorem physicalCylinderFlatClass_ae (u : PhysicalCylinderL2) :
    (physicalCylinderFlatClass u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] u :=
  (physicalCylinder_memLp_flat u).coeFn_toLp

theorem physicalNormalize_eq_smul_flat (u : PhysicalCylinderL2) :
    physicalNormalize u = (spinNormalization : ℂ) • physicalCylinderFlatClass u := by
  apply Lp.ext
  filter_upwards [coeFn_physicalNormalize u,physicalCylinderFlatClass_ae u,
    Lp.coeFn_smul (spinNormalization : ℂ) (physicalCylinderFlatClass u)] with p h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2]
  rfl

theorem physicalCylinderHeat_flat_ae (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : PhysicalCylinderL2) :
    (physicalCylinderHeat ℓ hℓ t u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      (cylinderHeatPositiveTime ℓ hℓ t (physicalCylinderFlatClass u) : CylinderCoordinates → ℂ) := by
  have hH : cylinderHeat ℓ hℓ t (physicalNormalize u) =
      (spinNormalization : ℂ) • cylinderHeatPositiveTime ℓ hℓ t (physicalCylinderFlatClass u) := by
    rw [physicalNormalize_eq_smul_flat,map_smul]
    simp only [cylinderHeat,if_neg ht.ne']
  have hd := coeFn_physicalDenormalize (cylinderHeat ℓ hℓ t (physicalNormalize u))
  change (physicalCylinderHeat ℓ hℓ t u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
    (fun p => (spinNormalization : ℂ)⁻¹ *
      cylinderHeat ℓ hℓ t (physicalNormalize u) p) at hd
  filter_upwards [hd,Lp.coeFn_smul (spinNormalization : ℂ)
    (cylinderHeatPositiveTime ℓ hℓ t (physicalCylinderFlatClass u))] with p hp hq
  rw [hH,hq,Pi.smul_apply] at hp
  have hα : (spinNormalization : ℂ) ≠ 0 := by exact_mod_cast spinNormalization_pos.ne'
  simpa only [smul_eq_mul,inv_mul_cancel_left₀ hα] using hp

def physicalCylinderHeatKernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (p q : CylinderCoordinates) : ℂ := cylinderHeatKernelSeries ℓ hℓ ht p q / (2 * Real.pi : ℝ)

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)

theorem physicalCylinderHeatKernel_flat_integrable (p : CylinderCoordinates) (u : PhysicalCylinderL2) :
    Integrable (fun q => cylinderHeatKernelSeries ℓ hℓ ht p q * u q) cylinderMeasure := by
  apply (cylinderHeatKernelSeries_mul_integrable ℓ hℓ ht p (physicalCylinderFlatClass u)).congr
  filter_upwards [physicalCylinderFlatClass_ae u] with q hq
  rw [hq]

theorem physicalCylinderHeatKernel_mul_integrable (p : CylinderCoordinates) (u : PhysicalCylinderL2) :
    Integrable (fun q => physicalCylinderHeatKernel ℓ hℓ ht p q * u q) physicalCylinderMeasure := by
  have hfun : (fun q => physicalCylinderHeatKernel ℓ hℓ ht p q * u q) =
      fun q => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (cylinderHeatKernelSeries ℓ hℓ ht p q * u q) := by
    funext q
    unfold physicalCylinderHeatKernel
    rw [div_eq_mul_inv]
    ring
  rw [hfun]
  exact ((physicalCylinderHeatKernel_flat_integrable ℓ hℓ ht p u).const_mul _).smul_measure spinMassScale_ne_top

theorem physicalCylinderHeatKernel_integral (p : CylinderCoordinates) (u : PhysicalCylinderL2) :
    (∫ q, physicalCylinderHeatKernel ℓ hℓ ht p q * u q ∂physicalCylinderMeasure) =
      ∫ q, cylinderHeatKernelSeries ℓ hℓ ht p q * u q ∂cylinderMeasure := by
  have hfun : (fun q => physicalCylinderHeatKernel ℓ hℓ ht p q * u q) =
      fun q => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (cylinderHeatKernelSeries ℓ hℓ ht p q * u q) := by
    funext q
    unfold physicalCylinderHeatKernel
    rw [div_eq_mul_inv]
    ring
  change (∫ q, physicalCylinderHeatKernel ℓ hℓ ht p q * u q
    ∂spinMassScale • cylinderMeasure) = _
  rw [integral_smul_measure,hfun,integral_const_mul]
  simp only [spinMassScale,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),Complex.real_smul]
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [mul_inv_cancel_left₀ hπ]

/-- Literal absolutely integrable kernel for the SAME original metric-weighted
spin heat, with its actual spin-frame/area normalization and original operator. -/
theorem physicalCylinderHeat_original_kernel (u : PhysicalCylinderL2) :
    (physicalCylinderHeat ℓ hℓ t u : CylinderCoordinates → ℂ) =ᵐ[physicalCylinderMeasure]
      fun p => ∫ q, physicalCylinderHeatKernel ℓ hℓ ht p q * u q ∂physicalCylinderMeasure := by
  apply physicalCylinder_ae_iff.mpr
  filter_upwards [physicalCylinderHeat_flat_ae ℓ hℓ ht u,
    cylinderHeat_original_kernel ℓ hℓ ht (physicalCylinderFlatClass u)] with p hp hq
  rw [hp,hq,physicalCylinderHeatKernel_integral]
  apply integral_congr_ae
  filter_upwards [physicalCylinderFlatClass_ae u] with q hu
  rw [hu]

end ArithCoh.Jorgenson.Degeneration.Spin
