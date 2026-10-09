module

public import RequestProject.Archimedean.ChartWeakDbarPointwise
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-! # The actual local weak product rule and cutoff-error cancellation -/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter Metric
open scoped Distributions ContDiff Topology Convolution

namespace ArithCoh.Archimedean

/-- Multiplication of a test by any globally smooth scalar coefficient. -/
def chartSmoothMulTest (m : ℂ → ℂ) (hm : ContDiff ℝ ∞ m)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) : 𝓓((⊤ : Opens ℂ), ℂ) :=
  ⟨fun z => m z * t z, hm.mul t.contDiff, t.hasCompactSupport.mul_left, subset_univ _⟩

theorem chartSmoothMulTest_support (m : ℂ → ℂ) (hm : ContDiff ℝ ∞ m)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    tsupport (chartSmoothMulTest m hm t : ℂ → ℂ) ⊆ tsupport (t : ℂ → ℂ) :=
  tsupport_mul_subset_right

theorem localDbar_contDiff {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (localDbar m) :=
  (dbarCoefficient.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.mp hm).2

theorem chartL2_mul_test_integrable (u : ChartL2) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    Integrable (fun z => u z * t z) volume := by
  simpa only [smul_eq_mul] using
    ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).integrable_smul_right_of_hasCompactSupport t.contDiff.continuous t.hasCompactSupport

/-- Multiplication preserves the local weak equation with the literal
Leibniz term. Equality of representatives is needed only on the test region. -/
theorem ChartHasWeakDbarOn.mul_of_ae_eq {u v w : ChartL2} {U : Set ℂ}
    (h : ChartHasWeakDbarOn u v U) {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hw : ∀ᵐ z ∂volume, z ∈ U → w z = m z * u z) :
    ChartHasWeakDbarOn w (fun z => m z * v z + localDbar m z * u z) U := by
  intro t ht
  let mt := chartSmoothMulTest m hm t
  let dt := chartSmoothMulTest (localDbar m) (localDbar_contDiff hm) t
  let md := chartSmoothMulTest m hm (chartDbar ⊤ t)
  have hv : Integrable (fun z => v z * (m z * t z)) volume :=
    chartL2_mul_test_integrable v mt
  have hd : Integrable (fun z => u z * (localDbar m z * t z)) volume :=
    chartL2_mul_test_integrable u dt
  have hmd : Integrable (fun z => u z * (m z * localDbar t z)) volume :=
    chartL2_mul_test_integrable u md
  have hprod : (∫ z, (m z * v z + localDbar m z * u z) * t z) =
      (∫ z, v z * (m z * t z)) + (∫ z, u z * (localDbar m z * t z)) := by
    rw [← integral_add hv hd]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hderiv : (∫ z, u z * localDbar mt z) =
      (∫ z, u z * (localDbar m z * t z)) +
        (∫ z, u z * (m z * localDbar t z)) := by
    rw [← integral_add hd hmd]
    apply integral_congr_ae
    filter_upwards with z
    change u z * localDbar (fun y => m y * t y) z = _
    rw [localDbar_mul (hm.differentiable (by simp) z)
      (t.contDiff.differentiable (by simp) z)]
    ring
  have hwm : (∫ z, w z * localDbar t z) = ∫ z, u z * (m z * localDbar t z) := by
    apply integral_congr_ae
    filter_upwards [hw] with z hz
    by_cases hzt : localDbar t z = 0
    · simp only [hzt, mul_zero]
    · rw [hz (ht (chartDbar_support ⊤ t (subset_tsupport _ hzt)))]
      ring
  have hh := h mt ((chartSmoothMulTest_support m hm t).trans ht)
  change (∫ z, v z * (m z * t z)) = -(∫ z, u z * localDbar mt z) at hh
  rw [hprod, hh, hderiv, hwm]
  ring

/-- If the two literal Leibniz terms cancel, the multiplied L2 class is
weakly holomorphic on the same open chart. -/
theorem ChartHasWeakDbarOn.weaklyHolomorphic_mul_of_cancel
    {u v w : ChartL2} {U : Set ℂ} (h : ChartHasWeakDbarOn u v U)
    {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hw : ∀ᵐ z ∂volume, z ∈ U → w z = m z * u z)
    (hc : ∀ᵐ z ∂volume, z ∈ U → m z * v z + localDbar m z * u z = 0) :
    ChartWeaklyHolomorphicOn w U := by
  intro t ht
  have he := h.mul_of_ae_eq hm hw t ht
  have hz : (∫ z, (m z * v z + localDbar m z * u z) * t z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hc] with z hz
    by_cases hzt : t z = 0
    · simp only [hzt, mul_zero, Pi.zero_apply]
    · rw [hz (ht (subset_tsupport _ hzt)), zero_mul]
      rfl
  rw [hz] at he
  exact neg_eq_zero.mp he.symm

/-- The homogeneous test equation is the zero-right-hand-side weak equation. -/
theorem ChartWeaklyHolomorphicOn.hasWeakDbarOn_zero {u : ChartL2} {U : Set ℂ}
    (h : ChartWeaklyHolomorphicOn u U) : ChartHasWeakDbarOn u (fun _ => 0) U := by
  intro t ht
  simp only [zero_mul, integral_zero, h t ht, neg_zero]

/-- The concrete homogeneous Weyl representative is holomorphic on the
smaller disk, in addition to being globally smooth and a.e. equal there. -/
theorem ChartWeaklyHolomorphicOn.exists_analytic_ae_eq_ball
    {u : ChartL2} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ChartWeaklyHolomorphicOn u (ball a R)) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ AnalyticOnNhd ℂ f (ball a (R / 8)) ∧
      (∀ᵐ z ∂volume, z ∈ ball a (R / 8) → f z = u z) := by
  obtain ⟨f, hf, heq⟩ := h.exists_contDiff_ae_eq_ball hR
  have hsub : ball a (R / 8) ⊆ ball a R := ball_subset_ball (by linarith)
  have hd := ((h.mono hsub).hasWeakDbarOn_zero).eqOn_localDbar_of_contDiff_ae_eq isOpen_ball continuousOn_const hf heq
  refine ⟨f, hf, ?_, heq⟩
  apply (localDbarForm_eq_zero_on_iff_analyticOnNhd isOpen_ball
    (hf.differentiable (by simp)).differentiableOn).mp
  intro z hz
  exact (form01_eq_zero_iff _).mpr (hd hz)

end ArithCoh.Archimedean
