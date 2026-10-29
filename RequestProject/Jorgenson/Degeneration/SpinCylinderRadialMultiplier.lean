module
public import RequestProject.Jorgenson.Degeneration.SpinRadialBoundedMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCoefficients

/-! Literal radial multiplication on the actual full cylinder L2 space -/
@[expose] public noncomputable section
open MeasureTheory Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (φ : BoundedContinuousFunction ℝ ℂ)

theorem cylinderRadialBounded_mul_memLp (u : CylinderL2) :
    MemLp (fun r => φ r.1 * u r) 2 cylinderMeasure := by
  apply (Lp.memLp u).of_le_mul
  · exact (φ.continuous.comp continuous_fst).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun r => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm r.1) (norm_nonneg _)

def cylinderRadialBoundedMulLinear : CylinderL2 →ₗ[ℂ] CylinderL2 where
  toFun u := (cylinderRadialBounded_mul_memLp φ u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(cylinderRadialBounded_mul_memLp φ (u + v)).coeFn_toLp,
      (cylinderRadialBounded_mul_memLp φ u).coeFn_toLp,(cylinderRadialBounded_mul_memLp φ v).coeFn_toLp,
      Lp.coeFn_add u v,Lp.coeFn_add ((cylinderRadialBounded_mul_memLp φ u).toLp _)
        ((cylinderRadialBounded_mul_memLp φ v).toLp _)] with r h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(cylinderRadialBounded_mul_memLp φ (c • u)).coeFn_toLp,
      (cylinderRadialBounded_mul_memLp φ u).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((cylinderRadialBounded_mul_memLp φ u).toLp _)] with r h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply]
    change φ r.1 * (c * u r) = c * (φ r.1 * u r)
    ring

theorem cylinderRadialBoundedMulLinear_ae (u : CylinderL2) :
    (cylinderRadialBoundedMulLinear φ u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] fun r => φ r.1 * u r :=
  (cylinderRadialBounded_mul_memLp φ u).coeFn_toLp

theorem cylinderRadialBoundedMulLinear_norm (u : CylinderL2) :
    ‖cylinderRadialBoundedMulLinear φ u‖ ≤ ‖φ‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cylinderRadialBoundedMulLinear_ae φ u] with r hr
  rw [hr,norm_mul]
  exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm r.1) (norm_nonneg _)

def cylinderRadialBoundedMultiplier : CylinderL2 →L[ℂ] CylinderL2 :=
  (cylinderRadialBoundedMulLinear φ).mkContinuous ‖φ‖ (cylinderRadialBoundedMulLinear_norm φ)

theorem cylinderRadialBoundedMultiplier_ae (u : CylinderL2) :
    (cylinderRadialBoundedMultiplier φ u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] fun r => φ r.1 * u r :=
  cylinderRadialBoundedMulLinear_ae φ u

theorem cylinderRadialBoundedMultiplier_norm (u : CylinderL2) :
    ‖cylinderRadialBoundedMultiplier φ u‖ ≤ ‖φ‖ * ‖u‖ := cylinderRadialBoundedMulLinear_norm φ u

theorem cylinderRadialBoundedMultiplier_opNorm_le : ‖cylinderRadialBoundedMultiplier φ‖ ≤ ‖φ‖ :=
  (cylinderRadialBoundedMultiplier φ).opNorm_le_bound (norm_nonneg _) (cylinderRadialBoundedMultiplier_norm φ)

theorem cylinderRadialBoundedMultiplier_mul (ψ : BoundedContinuousFunction ℝ ℂ) (u : CylinderL2) :
    cylinderRadialBoundedMultiplier (φ * ψ) u = cylinderRadialBoundedMultiplier φ (cylinderRadialBoundedMultiplier ψ u) := by
  apply Lp.ext
  filter_upwards [cylinderRadialBoundedMultiplier_ae (φ * ψ) u,
    cylinderRadialBoundedMultiplier_ae φ (cylinderRadialBoundedMultiplier ψ u),cylinderRadialBoundedMultiplier_ae ψ u]
    with r h1 h2 h3
  rw [h1,h2,h3]
  change (φ r.1 * ψ r.1) * u r = φ r.1 * (ψ r.1 * u r)
  ring

theorem cylinderRadialBoundedMultiplier_coefficient (u : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (cylinderRadialBoundedMultiplier φ u) =
      radialBoundedMultiplier φ (cylinderCoefficientL2 n u) := by
  apply Lp.ext
  have ha : (cylinderRadialBoundedMultiplier φ u : CylinderCoordinates → ℂ) =ᵐ[
      (volume : Measure ℝ).prod angularMeasure] (fun p => φ p.1 * u p) :=
    cylinderRadialBoundedMultiplier_ae φ u
  filter_upwards [coeFn_cylinderCoefficientL2 n (cylinderRadialBoundedMultiplier φ u),
    radialBoundedMultiplier_ae φ (cylinderCoefficientL2 n u),
    coeFn_cylinderCoefficientL2 n u,Measure.ae_ae_of_ae_prod ha] with r h1 h2 h3 h4
  rw [h1,h2,h3]
  unfold cylinderCoefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h4] with θ hθ
  rw [hθ]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
