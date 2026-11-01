module

public import RequestProject.Jorgenson.Degeneration.FayCompactKernelFamily

/-! # The fixed scalar pole-circle family in the sewing Banach space

Restrict the fixed scalar kernel to its compact pole circle, curry it in the
compact-open norm, then precompose with the actual angular circle map. Joint
scalar continuity and scalar holomorphy prove the required Banach properties.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Fay

abbrev PoleCircle (ρ : ℝ) := ↥(Metric.sphere (0 : ℂ) ρ)

instance poleCircleCompactSpace (ρ : ℝ) : CompactSpace (PoleCircle ρ) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) ρ)

def poleAngle (ρ : ℝ) (hρ : 0 < ρ) : C(ℝ, PoleCircle ρ) where
  toFun t := ⟨circleMap 0 ρ t, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ]⟩
  continuous_toFun := (continuous_circleMap 0 ρ).subtype_mk _

def angularKernelFamily (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) (z : ℂ) : AngularFunctions :=
  precomposeBoundedCLM (poleAngle ρ hρ)
    (compactKernelFamily (fun z (w : PoleCircle ρ) => H z w) z)

theorem poleKernel_joint (H : ℂ → ℂ → ℂ) (ρ : ℝ) {U : Set ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ)) :
    ContinuousOn (Function.uncurry (fun z (w : PoleCircle ρ) => H z w)) (U ×ˢ univ) := by
  have hp : Continuous (fun p : ℂ × PoleCircle ρ => (p.1, (p.2 : ℂ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact hH.comp hp.continuousOn (fun p hp => ⟨hp.1, p.2.property⟩)

theorem angularKernelFamily_apply (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) {U : Set ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ))
    {z : ℂ} (hz : z ∈ U) (t : ℝ) :
    angularKernelFamily H ρ hρ z t = H z (circleMap 0 ρ t) :=
  compactKernelFamily_apply _ (poleKernel_joint H ρ hH) hz (poleAngle ρ hρ t)

/-- Pointwise reconstruction needs only continuity of this one fixed
pole-circle section; it also applies to a zero extension outside a chart. -/
theorem angularKernelFamily_apply_of_continuousOn (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (z : ℂ) (hc : ContinuousOn (H z) (Metric.sphere (0 : ℂ) ρ)) (t : ℝ) :
    angularKernelFamily H ρ hρ z t = H z (circleMap 0 ρ t) := by
  change (ContinuousMap.mkD (fun w : PoleCircle ρ => H z w) 0) (poleAngle ρ hρ t) = _
  exact ContinuousMap.mkD_apply_of_continuous hc.restrict

theorem angularKernelFamily_continuousOn (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) {U : Set ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ)) :
    ContinuousOn (angularKernelFamily H ρ hρ) U :=
  (precomposeBoundedCLM (poleAngle ρ hρ)).continuous.comp_continuousOn
    (compactKernelFamily_continuousOn _ (poleKernel_joint H ρ hH))

theorem angularKernelFamily_holomorphic (H : ℂ → ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ) {U : Set ℂ}
    (hU : IsOpen U) (hH : ContinuousOn (Function.uncurry H) (U ×ˢ Metric.sphere 0 ρ))
    (hs : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z => H z w) U) :
    DifferentiableOn ℂ (angularKernelFamily H ρ hρ) U := by
  exact (precomposeBoundedCLM (poleAngle ρ hρ)).differentiable.comp_differentiableOn
    (compactKernelFamily_holomorphic _ hU (poleKernel_joint H ρ hH) (fun w => hs w w.property))

end ArithCoh.Jorgenson.Degeneration.Fay
