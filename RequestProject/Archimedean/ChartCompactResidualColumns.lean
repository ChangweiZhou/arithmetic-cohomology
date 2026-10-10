module

public import RequestProject.Archimedean.ChartCompactSchurColumns
public import RequestProject.Archimedean.ChartSourceFrozenResidualTest
public import RequestProject.Archimedean.ChartCompactResidualSchur
public import RequestProject.Archimedean.ChartL2

/-! The actual differential residual Schur operator is the Bochner integral
of its genuine compact chart-test columns for every plane L2 input. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1)

theorem continuous_chartCompactResidualKernel_slice {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℂ × ℂ => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc := (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t, p.1, p.2) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from ⟨ht, mem_univ _⟩))
  exact hc.comp (f := fun q : ℂ × ℂ => (t, q.1, q.2)) (x := p)
    (continuous_const.prodMk continuous_id).continuousAt

theorem chartSourceFrozenResidualTest_L2_ae {t : ℝ} (ht : 0 < t) (y : ℂ) :
    (chartTestL2 (chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y) : ℂ → ℂ) =ᵐ[volume]
      fun x => chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y := by
  apply (coeFn_chartTestL2 _).trans
  exact Eventually.of_forall (fun x =>
    (chartSourceFrozenResidualTest_apply A H hA hH hApos hHpos θ χ ht x y).trans
      (chartCompactResidualKernel_pos A H hA hH hApos hHpos θ χ ht x y).symm)

theorem chartCompactResidual_integrable_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y •
      chartTestL2 (chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y)) := by
  let K := chartCompactResidualKernel A H hA hH hApos hHpos θ χ t
  have hc := continuous_chartCompactResidualKernel_slice A H hA hH hApos hHpos θ χ ht
  have htarget : ∀ x y : ℂ, x ∉ tsupport θ → K x y = 0 := fun x y hx =>
    chartCompactResidualKernel_target_zero A H hA hH hApos hHpos θ χ t hx y
  have hsource : ∀ x y : ℂ, y ∉ tsupport χ → K x y = 0 := fun x y hy =>
    chartCompactResidualKernel_source_zero A H hA hH hApos hHpos θ χ t x hy
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact integrable_planeL2_compact_columns K _ (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenResidualTest_L2_ae A H hA hH hApos hHpos θ χ ht)
    htarget hsource hc hB hb u

theorem chartCompactResidualOperator_eq_integral_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht u =
      ∫ y : ℂ, u y • chartTestL2 (chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y) := by
  let K := chartCompactResidualKernel A H hA hH hApos hHpos θ χ t
  have hc := continuous_chartCompactResidualKernel_slice A H hA hH hApos hHpos θ χ ht
  have htarget : ∀ x y : ℂ, x ∉ tsupport θ → K x y = 0 := fun x y hx =>
    chartCompactResidualKernel_target_zero A H hA hH hApos hHpos θ χ t hx y
  have hsource : ∀ x y : ℂ, y ∉ tsupport χ → K x y = 0 := fun x y hy =>
    chartCompactResidualKernel_source_zero A H hA hH hApos hHpos θ χ t x hy
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact compactSchur_operator_eq_integral_columns
    (chartCompactResidualSchur A H hA hH hApos hHpos θ χ hχ t ht) _ (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenResidualTest_L2_ae A H hA hH hApos hHpos θ χ ht)
    htarget hsource hc hB hb u

end ArithCoh.Archimedean
