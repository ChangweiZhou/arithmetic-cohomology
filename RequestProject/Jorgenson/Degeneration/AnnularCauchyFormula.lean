module

public import RequestProject.Jorgenson.Degeneration.ComplexAnnulusGeometry

/-! # Cauchy's formula on the actual plumbing annulus

The two boundary integrals recover an arbitrary holomorphic coefficient at
an interior point. No Laurent expansion or sewing representation is assumed.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

theorem cauchy_boundary_difference {r R : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedAnnulus r R)) {z : ℂ}
    (hz : r < ‖z‖ ∧ ‖z‖ < R) :
    (∮ ζ in C(0, R), (ζ - z)⁻¹ * f ζ) -
      (∮ ζ in C(0, r), (ζ - z)⁻¹ * f ζ) = (2 * Real.pi * I : ℂ) * f z := by
  have hrR : r ≤ R := le_of_lt (hz.1.trans hz.2)
  have hR : 0 ≤ R := hr.le.trans hrR
  have hq : DifferentiableOn ℂ (dslope f z) (closedAnnulus r R) :=
    (differentiableOn_dslope (closedAnnulus_mem_nhds hz)).mpr hf
  have heq := circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) countable_empty hq.continuousOn
    (fun ζ hζ => hq.differentiableAt (closedAnnulus_mem_nhds (mem_openAnnulus.mp hζ.1)))
  have boundary : ∀ ρ : ℝ, 0 ≤ ρ → r ≤ ρ → ρ ≤ R →
      (∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ζ ≠ z) →
      (∮ ζ in C(0, ρ), dslope f z ζ) =
        (∮ ζ in C(0, ρ), (ζ - z)⁻¹ * f ζ) -
          (∮ ζ in C(0, ρ), (ζ - z)⁻¹) * f z := by
    intro ρ hρ hlo hhi hne
    have hc : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Metric.sphere 0 ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀
        (fun ζ hζ => sub_ne_zero.mpr (hne ζ hζ))
    have hfeq : EqOn (dslope f z)
        (fun ζ => (ζ - z)⁻¹ • f ζ - (ζ - z)⁻¹ • f z) (Metric.sphere 0 ρ) := by
      intro ζ hζ
      calc
        dslope f z ζ = (ζ - z)⁻¹ • (f ζ - f z) := Function.update_of_ne (hne ζ hζ) ..
        _ = (ζ - z)⁻¹ • f ζ - (ζ - z)⁻¹ • f z := smul_sub _ _ _
    rw [circleIntegral.integral_congr hρ hfeq, circleIntegral.integral_sub
      ((hc.smul (hf.continuousOn.mono (sphere_subset_closedAnnulus hlo hhi))).circleIntegrable hρ)
      ((hc.smul continuousOn_const).circleIntegrable hρ),
      circleIntegral.integral_smul_const]
    rfl
  rw [boundary R hR hrR le_rfl (fun _ hζ => ne_of_outer_sphere hz.2 hζ),
    boundary r hr.le le_rfl hrR (fun _ hζ => ne_of_inner_sphere hz.1 hζ),
    reciprocal_integral_zero hr.le hz.1,
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hz.2)] at heq
  linear_combination heq

theorem cauchy_normalized_boundary_difference {r R : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedAnnulus r R)) {z : ℂ}
    (hz : r < ‖z‖ ∧ ‖z‖ < R) :
    (2 * Real.pi * I : ℂ)⁻¹ *
      ((∮ ζ in C(0, R), (ζ - z)⁻¹ * f ζ) -
        (∮ ζ in C(0, r), (ζ - z)⁻¹ * f ζ)) = f z := by
  rw [cauchy_boundary_difference hr hf hz, ← mul_assoc,
    inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
