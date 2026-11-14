module

public import RequestProject.Jorgenson.Degeneration.PlumbingUniformNeckLimit

/-! # Spatial derivatives of the actual neck density through pinching -/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- Spatial differentiation preserves joint smoothness at the limiting parameter. -/
theorem regularNeckDensity_spatial_contDiffAt {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (n : ℕ) : ContDiffAt ℝ ∞
      (fun p : ℝ × ℂ => iteratedFDeriv ℝ n (regularNeckDensity p.1) p.2) (0, z) := by
  induction n with
  | zero =>
    exact (regularNeckDensity_joint_contDiffAt hz hz1).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap : _ →L[ℝ] _)
  | succ n ih =>
    have hp : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℂ) × ℂ => (q.1.1, q.2)) ((0, z), z) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hs : ContDiffAt ℝ ∞
        (Function.uncurry (fun p : ℝ × ℂ => fun y : ℂ =>
          iteratedFDeriv ℝ n (regularNeckDensity p.1) y)) ((0, z), z) :=
      by simpa only [Function.comp_def, Function.uncurry] using ih.comp ((0, z), z) hp
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
        fderiv ℝ (fun y => iteratedFDeriv ℝ n (regularNeckDensity p.1) y) p.2) (0,z) :=
      hs.fderiv contDiffAt_snd (by simp)
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℂ) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap :
        _ →L[ℝ] _)

/-- Compactness upgrades the actual joint differential limits to uniform estimates. -/
theorem regularNeckDensity_spatial_uniform {α : Type*} {F : Filter α}
    {a : α → ℝ} (ha : Tendsto a F (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n (regularNeckDensity (a t)) z)
      (fun z => iteratedFDeriv ℝ n (regularNeckDensity 0) z) F K := by
  let D := fun p : ℝ × ℂ => iteratedFDeriv ℝ n (regularNeckDensity p.1) p.2
  have hc : ∀ p ∈ ({0} : Set ℝ) ×ˢ K, ContinuousAt D p := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx0 : x = 0 := hx
    subst x
    exact (regularNeckDensity_spatial_contDiffAt (hinside z hz).1 (hinside z hz).2 n).continuousAt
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

/-- Equality on the punctured unit disk identifies the actual spatial differential. -/
theorem neckModelDensity_spatial_eq_regular (τ : Parameter) {z : ℂ}
    (hz : z ≠ 0) (hz1 : ‖z‖ < 1) (n : ℕ) :
    iteratedFDeriv ℝ n (neckModelDensity τ) z =
      iteratedFDeriv ℝ n (regularNeckDensity (Real.pi / τ.logLength)) z := by
  have hne : ∀ᶠ y : ℂ in 𝓝 z, y ≠ 0 := eventually_ne_nhds hz
  have hlt : ∀ᶠ y : ℂ in 𝓝 z, ‖y‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz1
  have he : neckModelDensity τ =ᶠ[𝓝 z] regularNeckDensity (Real.pi / τ.logLength) := by
    filter_upwards [hne, hlt] with y hy hy1
    exact neckModelDensity_eq_regular τ hy hy1
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- Every actual spatial differential converges uniformly on fixed compact subannuli. -/
theorem neckModelDensity_spatial_uniform_cusp {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n (neckModelDensity (τ t)) z)
      (iteratedFDeriv ℝ n cuspDensity) F K := by
  have h := regularNeckDensity_spatial_uniform
    ((parameterLogLength_tendsto τ hτ).const_div_atTop Real.pi) K hK hinside n
  have hzero : regularNeckDensity 0 = cuspDensity := funext regularNeckDensity_zero
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with t ht
  intro z hz
  simpa only [neckModelDensity_spatial_eq_regular (τ t) (hinside z hz).1
    (hinside z hz).2, hzero] using ht z hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
