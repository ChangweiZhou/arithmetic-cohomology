module

public import RequestProject.Jorgenson.Degeneration.AnnularRegularParts

/-! # Decomposing an arbitrary holomorphic neck coefficient

An arbitrary holomorphic annular coefficient is the sum of its residue term,
a regular outer disk function, and the reflected regular inner disk function.
All three are constructed by actual contour integration of the coefficient.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

theorem reflected_argument_mem {r : ℝ} (hr : 0 < r) {τ z : ℂ}
    (hτ : τ ≠ 0) (hz : r < ‖z‖) : τ / z ∈ Metric.ball (0 : ℂ) (‖τ‖ / r) := by
  have hzpos : 0 < ‖z‖ := hr.trans hz
  have hτpos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  simp only [Metric.mem_ball, dist_zero_right, norm_div]
  exact (div_lt_div_iff₀ hzpos hr).mpr (mul_lt_mul_of_pos_left hz hτpos)

theorem inner_contour_identity (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {τ z : ℂ}
    (hτ : τ ≠ 0) (hz : r < ‖z‖)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) :
    (∮ ζ in C(0, r), (ζ - z)⁻¹ * f ζ) =
      -z⁻¹ * (∮ ζ in C(0, r), f ζ) +
        (τ / z ^ 2) * (∮ ζ in C(0, r), (τ / z - τ / ζ)⁻¹ * f ζ) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz))
  have hw := reflected_argument_mem hr hτ hz
  have hkernel : ContinuousOn (fun ζ : ℂ => (τ / z - τ / ζ)⁻¹ * f ζ)
      (Metric.sphere 0 r) :=
    (reflectedKernel_continuousOn f hr τ hf).comp (f := fun ζ : ℂ => (τ / z, ζ))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hζ => ⟨hw, hζ⟩)
  have heq : EqOn (fun ζ : ℂ => (ζ - z)⁻¹ * f ζ)
      (fun ζ => -z⁻¹ * f ζ + (τ / z ^ 2) * ((τ / z - τ / ζ)⁻¹ * f ζ))
      (Metric.sphere 0 r) := by
    intro ζ hζ
    have hζ0 := circle_ne_zero hr hζ
    have hζz := sub_ne_zero.mpr (ne_of_inner_sphere hz hζ)
    have hden := reflected_denominator_ne hr τ hw hζ
    field_simp [hτ, hz0, hζ0, hζz, hden]
    ring
  have hi₁ : CircleIntegrable (fun ζ : ℂ => -z⁻¹ * f ζ) 0 r :=
    (continuousOn_const.mul hf).circleIntegrable hr.le
  have hi₂ : CircleIntegrable
      (fun ζ : ℂ => (τ / z ^ 2) * ((τ / z - τ / ζ)⁻¹ * f ζ)) 0 r :=
    (continuousOn_const.mul hkernel).circleIntegrable hr.le
  rw [circleIntegral.integral_congr hr.le heq,
    circleIntegral.integral_add hi₁ hi₂,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]

theorem sewing_decomposition {r R : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedAnnulus r R)) {τ z : ℂ} (hτ : τ ≠ 0)
    (hz : r < ‖z‖ ∧ ‖z‖ < R) :
    f z = residue f r / z + positivePart f R z -
      τ / z ^ 2 * reflectedPart f r τ (τ / z) := by
  have hc := cauchy_normalized_boundary_difference hr hf hz
  have hi := inner_contour_identity f hr hτ hz.1
    (hf.continuousOn.mono (sphere_subset_closedAnnulus le_rfl (hz.1.trans hz.2).le))
  rw [hi] at hc
  unfold residue positivePart reflectedPart
  rw [← hc]
  simp only [div_eq_mul_inv]
  ring

/-- The regular functions exist for every holomorphic annular coefficient,
with their full disk holomorphy proved rather than assumed. -/
theorem exists_regular_decomposition {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedAnnulus r R))
    {τ : ℂ} (hτ : τ ≠ 0) :
    ∃ (a b : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ a (Metric.ball 0 R) ∧
      DifferentiableOn ℂ b (Metric.ball 0 (‖τ‖ / r)) ∧
      ∀ z ∈ openAnnulus r R, f z = c / z + a z - τ / z ^ 2 * b (τ / z) := by
  refine ⟨positivePart f R, reflectedPart f r τ, residue f r, ?_, ?_, ?_⟩
  · exact positivePart_holomorphic f (hr.trans hrR)
      (hf.continuousOn.mono (sphere_subset_closedAnnulus hrR.le le_rfl))
  · exact reflectedPart_holomorphic f hr τ
      (hf.continuousOn.mono (sphere_subset_closedAnnulus le_rfl hrR.le))
  · intro z hz
    exact sewing_decomposition hr hf hτ (mem_openAnnulus.mp hz)

/-- At the actual plumbing radii both regular terms live on the unit disk. -/
theorem unit_neck_decomposition {f : ℂ → ℂ} {τ : ℂ} (hτ : τ ≠ 0)
    (hsmall : ‖τ‖ < 1) (hf : DifferentiableOn ℂ f (closedAnnulus ‖τ‖ 1)) :
    ∃ (a b : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ a (Metric.ball 0 1) ∧
      DifferentiableOn ℂ b (Metric.ball 0 1) ∧
      ∀ z ∈ openAnnulus ‖τ‖ 1, f z = c / z + a z - τ / z ^ 2 * b (τ / z) := by
  simpa only [div_self (norm_ne_zero_iff.mpr hτ)] using
    exists_regular_decomposition (norm_pos_iff.mpr hτ) hsmall hf hτ

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
