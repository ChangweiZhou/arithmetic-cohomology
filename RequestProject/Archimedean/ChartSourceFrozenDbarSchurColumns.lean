module

public import RequestProject.Archimedean.ChartSourceFrozenDbarSchur
public import RequestProject.Archimedean.ChartCompactSchurColumns
public import RequestProject.Archimedean.ChartL2

/-! The actual derivative Schur operator is the Bochner integral of the
literal dbar test columns. Compact support supplies column continuity and
integrability on every plane-L2 input. The resulting operator estimate
retains cancellation inside the integral. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1)

theorem chartSourceFrozenDbarColumn_L2_ae (t : ℝ) (y : ℂ) :
    (chartTestL2 (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y)) : ℂ → ℂ)
      =ᵐ[volume] fun x => chartSourceFrozenDbarKernel A H θ χ t x y :=
  coeFn_chartTestL2 _

include hA hApos hHpos in
theorem continuous_chartSourceFrozenDbarColumns {t : ℝ} (ht : 0 < t) :
    Continuous (fun y : ℂ => chartTestL2 (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y))) := by
  let K := chartSourceFrozenDbarKernel A H θ χ t
  have hc := continuous_chartSourceFrozenDbarKernel_slice A H hA hApos hHpos θ χ ht
  have htarget := chartSourceFrozenDbarKernel_target_zero A H θ χ t
  have hsource := chartSourceFrozenDbarKernel_source_zero A H hApos hHpos θ χ t
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact continuous_planeL2_compact_columns K _ (tsupport θ) θ.hasCompactSupport
    (chartSourceFrozenDbarColumn_L2_ae A H θ χ t) htarget hc hB hb

include hA hApos hHpos in
theorem chartSourceFrozenDbar_integrable_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2
      (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y))) := by
  let K := chartSourceFrozenDbarKernel A H θ χ t
  have hc := continuous_chartSourceFrozenDbarKernel_slice A H hA hApos hHpos θ χ ht
  have htarget := chartSourceFrozenDbarKernel_target_zero A H θ χ t
  have hsource := chartSourceFrozenDbarKernel_source_zero A H hApos hHpos θ χ t
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact integrable_planeL2_compact_columns K _ (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenDbarColumn_L2_ae A H θ χ t) htarget hsource hc hB hb u

theorem chartSourceFrozenDbarOperator_eq_integral_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht u =
      ∫ y : ℂ, u y • chartTestL2 (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y)) := by
  let K := chartSourceFrozenDbarKernel A H θ χ t
  have hc := continuous_chartSourceFrozenDbarKernel_slice A H hA hApos hHpos θ χ ht
  have htarget := chartSourceFrozenDbarKernel_target_zero A H θ χ t
  have hsource := chartSourceFrozenDbarKernel_source_zero A H hApos hHpos θ χ t
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact compactSchur_operator_eq_integral_columns
    (chartSourceFrozenDbarSchur A H hA hH hApos hHpos θ χ hχ t ht) _ (tsupport θ) (tsupport χ)
    θ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenDbarColumn_L2_ae A H θ χ t) htarget hsource hc hB hb u

theorem chartSourceFrozenDbar_integral_columns_norm_le {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    ‖∫ y : ℂ, u y • chartTestL2 (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y))‖ ≤
      (chartSourceFrozenDbarSchurConstant A H hA hH hApos hHpos θ χ hχ *
        (1 + 1 / Real.sqrt t)) * ‖u‖ := by
  rw [← chartSourceFrozenDbarOperator_eq_integral_columns A H hA hH hApos hHpos θ χ hχ ht u]
  exact ((chartSourceFrozenDbarOperator A H hA hH hApos hHpos θ χ hχ t ht).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right
      (chartSourceFrozenDbarOperator_norm_le A H hA hH hApos hHpos θ χ hχ t ht) (norm_nonneg _))

end ArithCoh.Archimedean
