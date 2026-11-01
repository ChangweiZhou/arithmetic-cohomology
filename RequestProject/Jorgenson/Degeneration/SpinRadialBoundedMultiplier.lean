module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGraphRepresentative

/-! # Literal bounded continuous multiplication on the actual radial L2 space -/
@[expose] public noncomputable section
open MeasureTheory Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (φ : BoundedContinuousFunction ℝ ℂ)

theorem radialBounded_mul_memLp (u : RadialL2) :
    MemLp (fun r => φ r * u r) 2 (volume : Measure ℝ) := by
  apply (Lp.memLp u).of_le_mul
  · exact φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun r => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm r) (norm_nonneg _)

def radialBoundedMulLinear : RadialL2 →ₗ[ℂ] RadialL2 where
  toFun u := (radialBounded_mul_memLp φ u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(radialBounded_mul_memLp φ (u + v)).coeFn_toLp,
      (radialBounded_mul_memLp φ u).coeFn_toLp,(radialBounded_mul_memLp φ v).coeFn_toLp,
      Lp.coeFn_add u v,Lp.coeFn_add ((radialBounded_mul_memLp φ u).toLp _)
        ((radialBounded_mul_memLp φ v).toLp _)] with r h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(radialBounded_mul_memLp φ (c • u)).coeFn_toLp,
      (radialBounded_mul_memLp φ u).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((radialBounded_mul_memLp φ u).toLp _)] with r h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply]
    change φ r * (c * u r) = c * (φ r * u r)
    ring

theorem radialBoundedMulLinear_ae (u : RadialL2) :
    (radialBoundedMulLinear φ u : ℝ → ℂ) =ᵐ[volume] fun r => φ r * u r :=
  (radialBounded_mul_memLp φ u).coeFn_toLp

theorem radialBoundedMulLinear_norm (u : RadialL2) :
    ‖radialBoundedMulLinear φ u‖ ≤ ‖φ‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [radialBoundedMulLinear_ae φ u] with r hr
  rw [hr,norm_mul]
  exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm r) (norm_nonneg _)

def radialBoundedMultiplier : RadialL2 →L[ℂ] RadialL2 :=
  (radialBoundedMulLinear φ).mkContinuous ‖φ‖ (radialBoundedMulLinear_norm φ)

theorem radialBoundedMultiplier_ae (u : RadialL2) :
    (radialBoundedMultiplier φ u : ℝ → ℂ) =ᵐ[volume] fun r => φ r * u r :=
  radialBoundedMulLinear_ae φ u

theorem radialBoundedMultiplier_norm (u : RadialL2) :
    ‖radialBoundedMultiplier φ u‖ ≤ ‖φ‖ * ‖u‖ := radialBoundedMulLinear_norm φ u

theorem radialBoundedMultiplier_opNorm_le : ‖radialBoundedMultiplier φ‖ ≤ ‖φ‖ :=
  (radialBoundedMultiplier φ).opNorm_le_bound (norm_nonneg _) (radialBoundedMultiplier_norm φ)

theorem radialBoundedMultiplier_mul (ψ : BoundedContinuousFunction ℝ ℂ) (u : RadialL2) :
    radialBoundedMultiplier (φ * ψ) u = radialBoundedMultiplier φ (radialBoundedMultiplier ψ u) := by
  apply Lp.ext
  filter_upwards [radialBoundedMultiplier_ae (φ * ψ) u,
    radialBoundedMultiplier_ae φ (radialBoundedMultiplier ψ u),radialBoundedMultiplier_ae ψ u]
    with r h1 h2 h3
  rw [h1,h2,h3]
  change (φ r * ψ r) * u r = φ r * (ψ r * u r)
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
