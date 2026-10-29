module

public import RequestProject.Jorgenson.Degeneration.PlumbingSpatialNeckLimit
public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedCuspLimit

/-! # Smooth regularized grafted metric in the fixed transition region -/

@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def regularGraftedDensity (A : ℂ → ℝ) (a : ℝ) (z : ℂ) : ℝ :=
  (1 - endCutoff (Real.log ‖z‖)) * regularNeckDensity a z +
    endCutoff (Real.log ‖z‖) * A z

theorem regularGraftedDensity_zero (A : ℂ → ℝ) (z : ℂ) :
    regularGraftedDensity A 0 z = graftedCuspDensity A z := by
  simp only [regularGraftedDensity, graftedCuspDensity, regularNeckDensity_zero]

theorem regularGraftedDensity_joint_contDiffAt (A : ℂ → ℝ) {z : ℂ}
    (hz : z ≠ 0) (hz1 : ‖z‖ < 1) (hA : ContDiffAt ℝ ∞ A z) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => regularGraftedDensity A p.1 p.2) (0, z) := by
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => Real.log ‖p.2‖) (0,z) :=
    (contDiffAt_snd.norm ℂ hz).log (norm_ne_zero_iff.mpr hz)
  have he := endCutoff_smooth.contDiffAt.comp (0,z) hl
  exact ((contDiffAt_const.sub he).mul (regularNeckDensity_joint_contDiffAt hz hz1)).add
    (he.mul (hA.comp (0,z) contDiffAt_snd))

/-- Spatial differentiation preserves joint smoothness at the limiting parameter. -/
theorem regularGraftedDensity_spatial_contDiffAt (A : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hA : ContDiffAt ℝ ∞ A z) (n : ℕ) : ContDiffAt ℝ ∞
      (fun p : ℝ × ℂ => iteratedFDeriv ℝ n (regularGraftedDensity A p.1) p.2) (0, z) := by
  induction n with
  | zero =>
    exact (regularGraftedDensity_joint_contDiffAt A hz hz1 hA).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap : _ →L[ℝ] _)
  | succ n ih =>
    have hp : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℂ) × ℂ => (q.1.1, q.2)) ((0, z), z) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hs : ContDiffAt ℝ ∞
        (Function.uncurry (fun p : ℝ × ℂ => fun y : ℂ =>
          iteratedFDeriv ℝ n (regularGraftedDensity A p.1) y)) ((0, z), z) :=
      by simpa only [Function.comp_def, Function.uncurry] using ih.comp ((0, z), z) hp
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
        fderiv ℝ (fun y => iteratedFDeriv ℝ n (regularGraftedDensity A p.1) y) p.2) (0,z) :=
      hs.fderiv contDiffAt_snd (by simp)
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℂ) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap :
        _ →L[ℝ] _)

/-- Compactness upgrades the actual joint differential limits to uniform estimates. -/
theorem regularGraftedDensity_spatial_uniform {α : Type*} {F : Filter α}
    {a : α → ℝ} (ha : Tendsto a F (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1)
    (A : ℂ → ℝ) (hA : ∀ z ∈ K, ContDiffAt ℝ ∞ A z) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n (regularGraftedDensity A (a t)) z)
      (fun z => iteratedFDeriv ℝ n (regularGraftedDensity A 0) z) F K := by
  let D := fun p : ℝ × ℂ => iteratedFDeriv ℝ n (regularGraftedDensity A p.1) p.2
  have hc : ∀ p ∈ ({0} : Set ℝ) ×ˢ K, ContinuousAt D p := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hx0 : x = 0 := hx
    subst x
    exact (regularGraftedDensity_spatial_contDiffAt A (hinside z hz).1 (hinside z hz).2 (hA z hz) n).continuousAt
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

end ArithCoh.Jorgenson.Degeneration.Plumbing
