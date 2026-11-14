module

public import RequestProject.Jorgenson.Degeneration.PlumbingSmoothNeckLimit
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Compact-uniform limits of every joint differential of the actual neck density -/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- Compactness upgrades the actual joint differential limits to uniform estimates. -/
theorem regularNeckDensity_iteratedFDeriv_uniform {α : Type*} {F : Filter α}
    {a : α → ℝ} (ha : Tendsto a F (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (a t, z))
      (fun z => iteratedFDeriv ℝ n
        (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (0, z)) F K := by
  let D := iteratedFDeriv ℝ n (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2)
  have hc : ∀ p ∈ ({0} : Set ℝ) ×ˢ K, ContinuousAt D p := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx0 : x = 0 := hx
    subst x
    exact (regularNeckDensity_joint_contDiffAt (hinside z hz).1 (hinside z hz).2).continuousAt_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_singleton.prod hK).uniformContinuousAt_of_continuousAt D hc
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hh⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [ha.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht
  intro z hz
  have hd : dist ((0 : ℝ), z) (a t, z) < δ := by
    simpa [Prod.dist_eq, Metric.mem_ball, dist_comm] using ht
  exact hh hd ⟨rfl, hz⟩

/-- The joint differential estimates apply to the actual degenerating plumbing parameter. -/
theorem neckModelDensity_joint_differential_uniform {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2)
        (Real.pi / (τ t).logLength, z))
      (fun z => iteratedFDeriv ℝ n
        (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) (0, z)) F K := by
  exact regularNeckDensity_iteratedFDeriv_uniform
    ((parameterLogLength_tendsto τ hτ).const_div_atTop Real.pi) K hK hinside n

/-- The actual scalar neck densities converge uniformly on every fixed compact subannulus. -/
theorem neckModelDensity_uniform_cusp {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) :
    TendstoUniformlyOn (fun t z => neckModelDensity (τ t) z) cuspDensity F K := by
  have hc : ∀ p ∈ ({0} : Set ℝ) ×ˢ K,
      ContinuousAt (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) p := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx0 : x = 0 := hx
    subst x
    exact (regularNeckDensity_joint_contDiffAt (hinside z hz).1
      (hinside z hz).2).continuousAt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_singleton.prod hK).uniformContinuousAt_of_continuousAt
    (fun p : ℝ × ℂ => regularNeckDensity p.1 p.2) hc
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hh⟩ := Metric.mem_uniformity_dist.mp hu
  have ha := (parameterLogLength_tendsto τ hτ).const_div_atTop Real.pi
  filter_upwards [ha.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht
  intro z hz
  have hd : dist ((0 : ℝ), z) (Real.pi / (τ t).logLength, z) < δ := by
    simpa [Prod.dist_eq, Metric.mem_ball, dist_comm] using And.intro ht hδ
  have h := hh hd ⟨rfl, hz⟩
  change dist (regularNeckDensity 0 z)
    (regularNeckDensity (Real.pi / (τ t).logLength) z) < ε at h
  rw [regularNeckDensity_zero] at h
  simpa only [neckModelDensity_eq_regular (τ t) (hinside z hz).1
    (hinside z hz).2] using h

end ArithCoh.Jorgenson.Degeneration.Plumbing
