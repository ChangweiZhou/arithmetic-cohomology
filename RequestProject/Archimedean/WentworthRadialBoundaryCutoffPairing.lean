module

public import RequestProject.Archimedean.WentworthRadialBoundaryCutoffGradient
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

/-!
The literal smooth half-collar cutoffs converge in every locally integrable
weak-gradient pairing. The first jets are eventually exact at each point,
and their uniform bound was derived from the actual transition and odd test.
This is the limit passage required to apply a disk-constrained Euler identity;
no boundary regularity, trace density, or weak residual vanishing is assumed.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

/-- The original weak-gradient pairing of the genuine cutoffs converges to
the literal exterior half-test pairing. The measure can be restricted to a
compact collar, so local L¹ gradients suffice in the geometric application. -/
theorem radialBoundaryCutoffTest_pairing_tendsto
    (b : ℝ) {φ : Plane → ℝ} (hCompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (μ : Measure Plane) (X Y : Plane → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    Tendsto (fun ε : ℝ => ∫ p, X p * dx (radialBoundaryCutoffTest b ε φ) p +
        Y p * dy (radialBoundaryCutoffTest b ε φ) p ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, if b < p.1 then
        X p * dx (radialOddTest b φ) p + Y p * dy (radialOddTest b φ) p
        else 0 ∂μ)) := by
  classical
  obtain ⟨B, hB, hBound⟩ :=
    radialBoundaryCutoffTest_exists_uniform_gradient_bound b hCompact hφ
  let bound : Plane → ℝ := fun p => B * (‖X p‖ + ‖Y p‖)
  have hInt : Integrable bound μ := (hX.norm.add hY.norm).const_mul B
  apply tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hInt ?_
  · exact Filter.Eventually.of_forall (fun ε => by
      have hc : ContDiff ℝ 2 (radialBoundaryCutoffTest b ε φ) :=
        (radialBoundaryCutoffTest_contDiff b ε hφ).of_le (by decide)
      exact (hX.aestronglyMeasurable.mul
        (contDiff_dx hc).continuous.aestronglyMeasurable).add
        (hY.aestronglyMeasurable.mul
          (contDiff_dy hc).continuous.aestronglyMeasurable))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Filter.Eventually.of_forall (fun p => by
      obtain ⟨hx, hy⟩ := hBound ε hε p.1 p.2
      calc
        ‖X p * dx (radialBoundaryCutoffTest b ε φ) p +
            Y p * dy (radialBoundaryCutoffTest b ε φ) p‖ ≤
            ‖X p‖ * ‖dx (radialBoundaryCutoffTest b ε φ) p‖ +
            ‖Y p‖ * ‖dy (radialBoundaryCutoffTest b ε φ) p‖ := by
          simpa only [norm_mul] using norm_add_le
            (X p * dx (radialBoundaryCutoffTest b ε φ) p)
            (Y p * dy (radialBoundaryCutoffTest b ε φ) p)
        _ ≤ ‖X p‖ * B + ‖Y p‖ * B := add_le_add
          (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = bound p := by dsimp only [bound]; ring)
  · exact Filter.Eventually.of_forall (fun p => by
      obtain ⟨δ, hδ, he⟩ := radialBoundaryCutoffTest_eventual_first_jet b hφ p.1 p.2
      have hevent : (fun ε : ℝ => X p * dx (radialBoundaryCutoffTest b ε φ) p +
          Y p * dy (radialBoundaryCutoffTest b ε φ) p) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun _ => if b < p.1 then
            X p * dx (radialOddTest b φ) p + Y p * dy (radialOddTest b φ) p
            else 0) := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        have hd := (he ε hε.1 hε.2).2
        change fderiv ℝ (radialBoundaryCutoffTest b ε φ) p = _ at hd
        unfold dx dy
        rw [hd]
        split_ifs <;> simp
      exact tendsto_const_nhds.congr' hevent.symm)

/-- Original local L¹ gradients on any compact collar give the actual
cutoff pairing limit there. No global integrability is imposed. -/
theorem radialBoundaryCutoffTest_pairing_tendsto_on_compact
    (b : ℝ) {φ : Plane → ℝ} (hCompact : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (μ : Measure Plane) (X Y : Plane → ℝ)
    (hX : LocallyIntegrable X μ) (hY : LocallyIntegrable Y μ)
    {s : Set Plane} (hs : IsCompact s) :
    Tendsto (fun ε : ℝ => ∫ p in s,
        X p * dx (radialBoundaryCutoffTest b ε φ) p +
        Y p * dy (radialBoundaryCutoffTest b ε φ) p ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p in s, if b < p.1 then
        X p * dx (radialOddTest b φ) p + Y p * dy (radialOddTest b φ) p
        else 0 ∂μ)) :=
  radialBoundaryCutoffTest_pairing_tendsto b hCompact hφ (μ.restrict s) X Y
    (hX.integrableOn_isCompact hs) (hY.integrableOn_isCompact hs)

end ArithCoh.Archimedean.WentworthCollar
end
