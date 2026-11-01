module

public import RequestProject.Jorgenson.Degeneration.PlumbingSmoothGraftedLimit

/-! # All-order convergence of the actual grafted neck metric -/

@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- A strict collar separation makes the opposite cutoff vanish on a neighborhood. -/
theorem neckDensity_spatial_eq_regularGrafted (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hsep : -Real.log ‖z‖ + 2 * Real.log 2 < τ.logLength) (n : ℕ) :
    iteratedFDeriv ℝ n (neckDensity τ A₁ A₂) z =
      iteratedFDeriv ℝ n (regularGraftedDensity A₁ (Real.pi / τ.logLength)) z := by
  have hl : ContinuousAt (fun y : ℂ => -τ.logLength - Real.log ‖y‖) z :=
    continuousAt_const.sub (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz))
  have hs : -τ.logLength - Real.log ‖z‖ < -2 * Real.log 2 := by linarith
  have hsmall := hl.eventually (gt_mem_nhds hs)
  have hne : ∀ᶠ y : ℂ in 𝓝 z, y ≠ 0 := eventually_ne_nhds hz
  have hlt : ∀ᶠ y : ℂ in 𝓝 z, ‖y‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz1
  have he : neckDensity τ A₁ A₂ =ᶠ[𝓝 z]
      regularGraftedDensity A₁ (Real.pi / τ.logLength) := by
    filter_upwards [hsmall, hne, hlt] with y hy hy0 hy1
    have hc : endCutoff (Real.log ‖neckSwap τ y‖) = 0 := by
      rw [neckSwap_log τ hy0]
      exact endCutoff_zero hy.le
    simp only [neckDensity, regularGraftedDensity, hc, sub_zero, zero_mul, add_zero,
      neckModelDensity_eq_regular τ hy0 hy1]
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- A single eventual parameter bound separates every point of a fixed compact set. -/
theorem compact_neck_separation {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hne : ∀ z ∈ K, z ≠ 0) :
    ∀ᶠ t in F, ∀ z ∈ K, -Real.log ‖z‖ + 2 * Real.log 2 < (τ t).logLength := by
  have hc : ContinuousOn (fun z : ℂ => -Real.log ‖z‖ + 2 * Real.log 2) K := by
    intro z hz
    exact ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr (hne z hz))).neg.add
      continuousAt_const).continuousWithinAt
  obtain ⟨b, hb⟩ := hK.bddAbove_image hc
  filter_upwards [(parameterLogLength_tendsto τ hτ).eventually (eventually_gt_atTop b)] with t ht
  intro z hz
  exact (hb (mem_image_of_mem _ hz)).trans_lt ht

/-- The actual grafted metric converges in every spatial derivative on fixed compact subannuli. -/
theorem neckDensity_spatial_uniform_graftedCusp {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1)
    (A₁ A₂ : ℂ → ℝ) (hA : ∀ z ∈ K, ContDiffAt ℝ ∞ A₁ z) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n (neckDensity (τ t) A₁ A₂) z)
      (iteratedFDeriv ℝ n (graftedCuspDensity A₁)) F K := by
  have h := regularGraftedDensity_spatial_uniform
    ((parameterLogLength_tendsto τ hτ).const_div_atTop Real.pi) K hK hinside A₁ hA n
  have hzero : regularGraftedDensity A₁ 0 = graftedCuspDensity A₁ :=
    funext (regularGraftedDensity_zero A₁)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, compact_neck_separation τ hτ K hK (fun z hz => (hinside z hz).1)]
    with t ht hs
  intro z hz
  simpa only [neckDensity_spatial_eq_regularGrafted (τ t) A₁ A₂
    (hinside z hz).1 (hinside z hz).2 (hs z hz), hzero] using ht z hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
