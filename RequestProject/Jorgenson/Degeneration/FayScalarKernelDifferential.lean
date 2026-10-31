module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.FayScalarCircleFamily
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials

/-! # A fixed scalar kernel gives an actual Banach-valued differential

Only scalar holomorphy, joint continuity on the compact pole circle, and the
ordinary derivative covector law are supplied. The Banach holomorphic covector
used by the sewing construction is produced by the proved Cauchy conversion.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

open ArithCoh.Jorgenson.Surface Differentials Conformal

universe u
variable {M : Type u} [TopologicalSpace M]

def scalarKernelDifferential (S : FiniteHolAtlas M) (ρ : ℝ) (hρ : 0 < ρ)
    (k : S.ι → ℂ → ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (Function.uncurry (k i)) ((S.chart i).target ×ˢ Metric.sphere 0 ρ))
    (hh : ∀ i w, w ∈ Metric.sphere (0 : ℂ) ρ →
      DifferentiableOn ℂ (fun z => k i z w) (S.chart i).target)
    (ht : ∀ i j z, z ∈ (transition S.chart i j).source → ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      k i z w = deriv (transition S.chart i j) z * k j (transition S.chart i j z) w) :
    Differential S AngularFunctions := by
  refine ⟨fun i => angularKernelFamily (k i) ρ hρ, ?_, ?_⟩
  · intro i
    exact angularKernelFamily_holomorphic (k i) ρ hρ (S.chart i).open_target (hc i) (hh i)
  · intro i j z hz
    change angularKernelFamily (k i) ρ hρ z =
      deriv (transition S.chart i j) z • angularKernelFamily (k j) ρ hρ (transition S.chart i j z)
    apply BoundedContinuousFunction.ext
    intro t
    change angularKernelFamily (k i) ρ hρ z t =
      deriv (transition S.chart i j) z * angularKernelFamily (k j) ρ hρ (transition S.chart i j z) t
    have htarget : transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hz.2
    rw [angularKernelFamily_apply (k i) ρ hρ (hc i) hz.1,
      angularKernelFamily_apply (k j) ρ hρ (hc j) htarget]
    apply ht i j z hz
    simp only [Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ]

theorem scalarKernelDifferential_coefficient (S : FiniteHolAtlas M) (ρ : ℝ) (hρ : 0 < ρ)
    (k : S.ι → ℂ → ℂ → ℂ)
    (hc : ∀ i, ContinuousOn (Function.uncurry (k i)) ((S.chart i).target ×ˢ Metric.sphere 0 ρ))
    (hh : ∀ i w, w ∈ Metric.sphere (0 : ℂ) ρ →
      DifferentiableOn ℂ (fun z => k i z w) (S.chart i).target)
    (ht : ∀ i j z, z ∈ (transition S.chart i j).source → ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      k i z w = deriv (transition S.chart i j) z * k j (transition S.chart i j z) w)
    (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) (t : ℝ) :
    coefficient (scalarKernelDifferential S ρ hρ k hc hh ht) i z t = k i z (circleMap 0 ρ t) :=
  angularKernelFamily_apply (k i) ρ hρ (hc i) hz t

end ArithCoh.Jorgenson.Degeneration.Fay
