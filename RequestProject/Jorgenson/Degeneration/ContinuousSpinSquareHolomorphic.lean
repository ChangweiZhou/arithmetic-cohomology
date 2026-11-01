module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAtlas
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A continuous nonzero complex square root of a holomorphic coefficient is
holomorphic. This permits the actual constructed bundle transitions to inherit
holomorphic regularity from their original canonical-square law. -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry

theorem differentiableAt_of_continuous_square {f : ℂ → ℂ} {x : ℂ}
    (hc : ContinuousAt f x) (hn : f x ≠ 0)
    (hd : DifferentiableAt ℂ (fun z => f z ^ 2) x) : DifferentiableAt ℂ f x := by
  have hn' : f x + f x ≠ 0 := by simpa only [← two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn
  have hden : Tendsto (fun z => f z + f x) (𝓝[≠] x) (𝓝 (f x + f x)) :=
    (hc.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have ht := hd.hasDerivAt.tendsto_slope.div hden hn'
  apply (hasDerivAt_iff_tendsto_slope.mpr (ht.congr' ?_)).differentiableAt
  have he : ∀ᶠ z in 𝓝[≠] x, f z + f x ≠ 0 := hden.eventually_ne hn'
  filter_upwards [he,self_mem_nhdsWithin] with z hz hzx
  change slope (fun z => f z ^ 2) x z / (f z + f x) = slope f x z
  simp only [slope_def_field]
  field_simp [hz,sub_ne_zero.mpr hzx]
  ring

/-- The square-law and continuity suffice on the actual open overlap. -/
theorem differentiableOn_of_continuous_square {f g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : ContinuousOn f U) (hn : ∀ z ∈ U, f z ≠ 0)
    (hd : DifferentiableOn ℂ g U) (he : ∀ z ∈ U, f z ^ 2 = g z) :
    DifferentiableOn ℂ f U := by
  intro z hz
  have hsq : (fun w => f w ^ 2) =ᶠ[𝓝 z] g := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact he w hw
  exact (differentiableAt_of_continuous_square
    (hc.continuousAt (hU.mem_nhds hz)) (hn z hz)
    (((hd z hz).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq hsq)).differentiableWithinAt

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
