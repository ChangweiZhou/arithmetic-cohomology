module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalMeasure

/-! # Explicit normalization of the actual geometric spin L² norm -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

def spinNormalization : ℝ := Real.sqrt (2 * Real.pi)

theorem spinNormalization_pos : 0 < spinNormalization :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

theorem normalizedSpin_memLp (f : PhysicalCylinderL2) :
    MemLp (fun p => (spinNormalization : ℂ) * f p) 2 cylinderMeasure := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (physicalCylinder_memLp_flat f).const_smul (spinNormalization : ℂ)

def physicalNormalize : PhysicalCylinderL2 →ₗ[ℂ] CylinderL2 where
  toFun f := (normalizedSpin_memLp f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(normalizedSpin_memLp (f + g)).coeFn_toLp,
      (normalizedSpin_memLp f).coeFn_toLp, (normalizedSpin_memLp g).coeFn_toLp,
      physicalCylinder_ae_iff.mp (Lp.coeFn_add f g),
      Lp.coeFn_add ((normalizedSpin_memLp f).toLp _) ((normalizedSpin_memLp g).toLp _)]
      with p h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(normalizedSpin_memLp (c • f)).coeFn_toLp,
      (normalizedSpin_memLp f).coeFn_toLp,
      physicalCylinder_ae_iff.mp (Lp.coeFn_smul c f),
      Lp.coeFn_smul c ((normalizedSpin_memLp f).toLp _)] with p h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
    change (spinNormalization : ℂ) * (c * f p) = c * ((spinNormalization : ℂ) * f p)
    ring

theorem coeFn_physicalNormalize (f : PhysicalCylinderL2) :
    (physicalNormalize f : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => (spinNormalization : ℂ) * f p := (normalizedSpin_memLp f).coeFn_toLp

theorem physicalNormalize_norm (f : PhysicalCylinderL2) : ‖physicalNormalize f‖ = ‖f‖ := by
  have hs : ‖physicalNormalize f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [physicalCylinder_norm_sq]
    have hn : ‖physicalNormalize f‖ ^ 2 =
        ∫ p, ‖physicalNormalize f p‖ ^ 2 ∂cylinderMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hn, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [coeFn_physicalNormalize f] with p hp
    rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [spinNormalization, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (physicalNormalize f), norm_nonneg f]

theorem denormalizedSpin_memLp (f : CylinderL2) :
    MemLp (fun p => (spinNormalization : ℂ)⁻¹ * f p) 2 physicalCylinderMeasure := by
  have h := ((Lp.memLp f).const_smul (spinNormalization : ℂ)⁻¹).smul_measure
    spinMassScale_ne_top
  simpa only [Pi.smul_apply, smul_eq_mul] using h

def physicalDenormalize (f : CylinderL2) : PhysicalCylinderL2 :=
  (denormalizedSpin_memLp f).toLp _

theorem coeFn_physicalDenormalize (f : CylinderL2) :
    (physicalDenormalize f : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => (spinNormalization : ℂ)⁻¹ * f p :=
  physicalCylinder_ae_iff.mp (denormalizedSpin_memLp f).coeFn_toLp

theorem physicalDenormalize_normalize (f : PhysicalCylinderL2) :
    physicalDenormalize (physicalNormalize f) = f := by
  apply Lp.ext
  apply physicalCylinder_ae_iff.mpr
  filter_upwards [coeFn_physicalDenormalize (physicalNormalize f), coeFn_physicalNormalize f]
    with p h1 h2
  rw [h1, h2, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast spinNormalization_pos.ne'

theorem physicalNormalize_denormalize (f : CylinderL2) :
    physicalNormalize (physicalDenormalize f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_physicalNormalize (physicalDenormalize f), coeFn_physicalDenormalize f]
    with p h1 h2
  rw [h1, h2, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast spinNormalization_pos.ne'

/-- The genuine metric-weighted spin coefficient norm is unitarily normalized, with exact inverse. -/
def physicalSpinUnitary : PhysicalCylinderL2 ≃ₗᵢ[ℂ] CylinderL2 where
  toFun := physicalNormalize
  invFun := physicalDenormalize
  left_inv := physicalDenormalize_normalize
  right_inv := physicalNormalize_denormalize
  map_add' := physicalNormalize.map_add
  map_smul' := physicalNormalize.map_smul
  norm_map' := physicalNormalize_norm

end ArithCoh.Jorgenson.Degeneration.Spin
