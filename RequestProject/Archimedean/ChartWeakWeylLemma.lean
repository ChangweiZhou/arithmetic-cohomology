module

public import RequestProject.Archimedean.ChartWeakHolomorphicRepresentative
public import RequestProject.Archimedean.ChartCauchyAnnulusKernel

/-!
# The concrete local Weyl lemma for weak dbar

The cutoff and nonsingular compact Cauchy kernel are constructed from actual
smooth bumps. No elliptic regularity, regularity-producing hypothesis, or
cohomology comparison is assumed.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- A real bump, considered as an actual complex chart test function. -/
def chartBumpTest {a : ℂ} (b : ContDiffBump a) : 𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨fun z => (b z : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), subset_univ _⟩

theorem chartBumpTest_tsupport_subset {a : ℂ} (b : ContDiffBump a) :
    tsupport (chartBumpTest b : ℂ → ℂ) ⊆ closedBall a b.rOut := by
  exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (b : ℂ → ℝ)).trans b.tsupport_eq.subset

/-- The cutoff derivative vanishes on the entire inner open disk. -/
theorem chartBumpTest_dbar_eq_zero {a z : ℂ} (b : ContDiffBump a)
    (hz : z ∈ ball a b.rIn) : chartDbar ⊤ (chartBumpTest b) z = 0 := by
  have he : (chartBumpTest b : ℂ → ℂ) =ᶠ[𝓝 z] (fun _ => (1 : ℂ)) := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hz] with w hw
    change (b w : ℂ) = 1
    change b w = 1 at hw
    rw [hw, Complex.ofReal_one]
  change dbarCoefficient (fderiv ℝ (chartBumpTest b) z) = 0
  rw [he.fderiv_eq]
  simp

/-- The actual closed support of the cutoff derivative lies in the annulus
between its inner and outer radii. -/
theorem chartBumpTest_dbar_tsupport_subset {a : ℂ} (b : ContDiffBump a) :
    tsupport (chartDbar ⊤ (chartBumpTest b) : ℂ → ℂ) ⊆
      {z : ℂ | b.rIn ≤ dist z a ∧ dist z a ≤ b.rOut} := by
  have hinner : tsupport (chartDbar ⊤ (chartBumpTest b) : ℂ → ℂ) ⊆
      {z : ℂ | b.rIn ≤ dist z a} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_id.dist continuous_const))
    intro z hz
    by_contra hn
    exact hz (chartBumpTest_dbar_eq_zero b (mem_ball.mpr (lt_of_not_ge hn)))
  intro z hz
  exact ⟨hinner hz, mem_closedBall.mp
    (chartBumpTest_tsupport_subset b (chartDbar_support ⊤ (chartBumpTest b) hz))⟩

/-- A genuine smooth representative of a weakly holomorphic L2 function on
an explicit smaller disk. The representative is globally smooth because the
proof uses a fixed smooth compactly supported convolution kernel. -/
theorem ChartWeaklyHolomorphicOn.exists_contDiff_ae_eq_ball
    {u : ChartL2} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ChartWeaklyHolomorphicOn u (ball a R)) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a (R / 8) → f z = u z) := by
  let b : ContDiffBump a :=
    { rIn := R / 4
      rOut := R / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let χ := chartBumpTest b
  obtain ⟨K, hK, hcK, hKeq⟩ :=
    exists_smoothCompactSupport_cauchyKernel_eqOn_annulus (R / 16) R
      (by positivity) (by linarith)
  refine ⟨chartCutoffKernel χ K u, ?_⟩
  apply h.ae_eq_smooth_cutoffKernel (r := 3 * R / 4) (by linarith) χ ?_ ?_ hK hcK ?_
  · exact (chartBumpTest_tsupport_subset b).trans
      (closedBall_subset_ball (show b.rOut < 3 * R / 4 by dsimp [b]; linarith))
  · intro x hx
    change (b x : ℂ) = 1
    rw [b.one_of_mem_closedBall ?_, Complex.ofReal_one]
    apply mem_closedBall.mpr
    have hx' := mem_ball.mp hx
    change dist x a ≤ R / 4
    linarith
  · intro x hx y hy
    apply hKeq
    have hx' : dist x a < R / 8 := mem_ball.mp hx
    have hy' := chartBumpTest_dbar_tsupport_subset b hy
    change R / 4 ≤ dist y a ∧ dist y a ≤ R / 2 at hy'
    have ht := dist_triangle y x a
    have ht' := dist_triangle x a y
    rw [dist_comm a y] at ht'
    rw [dist_comm y x] at ht
    change R / 16 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R
    rw [← dist_eq_norm]
    constructor <;> linarith

/-- The Weyl representative is local on an arbitrary open chart, with only
the actual distributional equation and the L2 hypothesis. -/
theorem ChartWeaklyHolomorphicOn.exists_contDiff_ae_eq_nhds
    {u : ChartL2} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartWeaklyHolomorphicOn u U) {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨f, hf, heq⟩ := (h.mono hRU).exists_contDiff_ae_eq_ball hR
  exact ⟨R / 8, by positivity,
    (ball_subset_ball (by linarith : R / 8 ≤ R)).trans hRU, f, hf, heq⟩

end ArithCoh.Archimedean
