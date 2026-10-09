module

public import RequestProject.Archimedean.ChartWeakWeylLemma
public import RequestProject.Archimedean.ChartLocalDolbeaultSolvability

/-!
# Local regularity for weak dbar with a smooth right-hand side

The inhomogeneous equation is reduced to the concrete homogeneous Weyl lemma
by subtracting the accepted local Cauchy solution, localized by an actual
compact cutoff. Both the weak equation and the conclusion are local.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- The actual local distributional equation, allowing a smooth local
right-hand side without requiring it to be globally square integrable. -/
def ChartHasWeakDbarOn (u : ChartL2) (v : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ t : 𝓓((⊤ : Opens ℂ), ℂ), tsupport (t : ℂ → ℂ) ⊆ U →
    (∫ z, v z * t z) = -(∫ z, u z * localDbar t z)

theorem ChartHasWeakDbarOn.mono {u : ChartL2} {v : ℂ → ℂ} {U V : Set ℂ}
    (h : ChartHasWeakDbarOn u v U) (hVU : V ⊆ U) : ChartHasWeakDbarOn u v V :=
  fun t ht => h t (ht.trans hVU)

theorem ChartHasWeakDbar.on {u v : ChartL2} (h : ChartHasWeakDbar u v) (U : Set ℂ) :
    ChartHasWeakDbarOn u v U := fun t _ => h.integral t

/-- Bilinear integration against a test is linear in the actual L2 class;
this automatically handles the arbitrary representatives of Lp subtraction. -/
theorem chartL2_sub_test_integral (u v : ChartL2) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    (∫ z, (u - v) z * t z) = (∫ z, u z * t z) - (∫ z, v z * t z) := by
  have he (w : ChartL2) : (∫ z, w z * t z) =
      inner ℂ (chartTestL2 (chartConj ⊤ t)) w := by
    simpa only [mul_comm] using chartTest_mul_integral_eq_inner w t
  simp only [he, inner_sub_right]

/-- Subtracting an actual smooth local solution produces the homogeneous
weak Cauchy--Riemann equation on that same set. -/
theorem ChartHasWeakDbarOn.sub_test_weaklyHolomorphic
    {u : ChartL2} {v : ℂ → ℂ} {U : Set ℂ} (h : ChartHasWeakDbarOn u v U)
    (s : 𝓓((⊤ : Opens ℂ), ℂ)) (hs : EqOn (localDbar s) v U) :
    ChartWeaklyHolomorphicOn (u - chartTestL2 s) U := by
  intro t ht
  have hv : (∫ z, v z * t z) = ∫ z, localDbar s z * t z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : t z = 0
    · simp only [hz, mul_zero]
    · rw [hs (ht (subset_tsupport _ hz))]
  have hw := h t ht
  rw [hv] at hw
  have hst := test_localDbar_integration_by_parts s t
  have he : (∫ z, u z * localDbar t z) = ∫ z, s z * localDbar t z :=
    neg_injective (hw.symm.trans (eq_neg_of_add_eq_zero_left hst))
  have hrep : (∫ z, chartTestL2 s z * localDbar t z) =
      ∫ z, s z * localDbar t z :=
    integral_congr_ae ((coeFn_chartTestL2 s).mono fun z hz => by
      dsimp only
      rw [hz])
  change (∫ z, (u - chartTestL2 s) z * chartDbar ⊤ t z) = 0
  rw [chartL2_sub_test_integral]
  change (∫ z, u z * localDbar t z) -
    (∫ z, chartTestL2 s z * localDbar t z) = 0
  rw [he, hrep, sub_self]

/-- A local L2 weak solution of dbar with a smooth right-hand side has a
smooth almost-everywhere representative near every point. The proof invokes
the actual local Cauchy solver and the constructed homogeneous Weyl lemma. -/
theorem ChartHasWeakDbarOn.exists_contDiff_ae_eq_nhds
    {u : ChartL2} {v : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : ChartHasWeakDbarOn u v U) (hv : ContDiffOn ℝ ∞ v U)
    {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball a r → f z = u z) := by
  obtain ⟨R, hR, hRU, g, hg, hdg⟩ :=
    exists_contDiff_localDbar_eqOn_ball hU ha hv
  obtain ⟨S, hS, hSR, s, hs, hsc, hsg⟩ :=
    exists_smoothCompactSupport_eqOn_ball isOpen_ball (mem_ball_self hR) hg.contDiffOn
  let t : 𝓓((⊤ : Opens ℂ), ℂ) := ⟨s, hs, hsc, subset_univ _⟩
  have hdt : EqOn (localDbar t) v (ball a S) := by
    intro z hz
    have he : s =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hsg hy
    change dbarCoefficient (fderiv ℝ s z) = v z
    rw [he.fderiv_eq]
    exact hdg (hSR hz)
  have hw := ((h.mono hRU).mono hSR).sub_test_weaklyHolomorphic t hdt
  obtain ⟨f, hf, hfu⟩ := hw.exists_contDiff_ae_eq_ball hS
  refine ⟨S / 8, by positivity,
    (ball_subset_ball (by linarith : S / 8 ≤ S)).trans (hSR.trans hRU),
    fun z => f z + s z, hf.add hs, ?_⟩
  filter_upwards [hfu, Lp.coeFn_sub u (chartTestL2 t), coeFn_chartTestL2 t]
    with z hz hsub ht
  intro hzball
  have he := hz hzball
  rw [hsub, Pi.sub_apply, ht] at he
  change f z = u z - s z at he
  rw [he, sub_add_cancel]

end ArithCoh.Archimedean
