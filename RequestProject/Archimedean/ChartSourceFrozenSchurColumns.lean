module

public import RequestProject.Archimedean.ChartCompactSchurColumns
public import RequestProject.Archimedean.ChartSourceFrozenResidualTest
public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartL2

/-! The literal source-frozen Schur operator is a Bochner integral of the
actual compact test columns, with the source density cancellation proved
by the original weighted column theorem. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)

include hA in
theorem continuous_chartSourceFrozenHeatKernel_slice {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℂ × ℂ => (chartSourceFrozenHeatKernel A ψ χ t p.1 p.2 : ℂ)) := by
  have hr : Continuous (fun p : ℂ × ℂ => chartSourceFrozenHeatKernel A ψ χ t p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc := (continuousOn_chartSourceFrozenHeatKernel A hA ψ χ).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (t, p.1, p.2) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from ⟨ht, mem_univ _⟩))
    exact hc.comp (f := fun q : ℂ × ℂ => (t, q.1, q.2)) (x := p)
      (continuous_const.prodMk continuous_id).continuousAt
  exact Complex.continuous_ofReal.comp hr

include hApos hHpos in
theorem chartSourceFrozenHeatColumn_L2_ae (t : ℝ) (y : ℂ) :
    (chartTestL2 (chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y) : ℂ → ℂ)
      =ᵐ[volume] fun x => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) := by
  apply (coeFn_chartTestL2 _).trans
  exact Eventually.of_forall (fun x => by
    rw [chartSourceFrozenHeatColumn_apply A H hApos hHpos]
    simp only [chartSourceFrozenHeatKernel, postcompComplex_apply, Complex.ofReal_mul]
    ring)

include hA hApos hHpos in
theorem chartSourceFrozen_integrable_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2
      (chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y)) := by
  let K : ℂ → ℂ → ℂ := fun x y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)
  have hc := continuous_chartSourceFrozenHeatKernel_slice A hA ψ χ ht
  have htarget (x y : ℂ) (hx : x ∉ tsupport ψ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_target_zero A ψ χ t hx y, Complex.ofReal_zero]
  have hsource (x y : ℂ) (hy : y ∉ tsupport χ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_source_zero A ψ χ t x hy, Complex.ofReal_zero]
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport ψ) (tsupport χ)
    ψ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact integrable_planeL2_compact_columns K _ (tsupport ψ) (tsupport χ)
    ψ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenHeatColumn_L2_ae A H hApos hHpos ψ χ t)
    htarget hsource hc hB hb u

include hA hApos hHpos in
theorem chartSourceFrozenOperator_eq_integral_columns {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht u =
      ∫ y : ℂ, u y • chartTestL2
        (chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y) := by
  let K : ℂ → ℂ → ℂ := fun x y => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)
  have hc := continuous_chartSourceFrozenHeatKernel_slice A hA ψ χ ht
  have htarget (x y : ℂ) (hx : x ∉ tsupport ψ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_target_zero A ψ χ t hx y, Complex.ofReal_zero]
  have hsource (x y : ℂ) (hy : y ∉ tsupport χ) : K x y = 0 := by
    simp only [K, chartSourceFrozenHeatKernel_source_zero A ψ χ t x hy, Complex.ofReal_zero]
  obtain ⟨B, hB, hb⟩ := exists_bound_compact_kernel K (tsupport ψ) (tsupport χ)
    ψ.hasCompactSupport χ.hasCompactSupport hc htarget hsource
  exact compactSchur_operator_eq_integral_columns
    (chartSourceFrozenSchur A hA hApos ψ χ hψ hχ t ht) _ (tsupport ψ) (tsupport χ)
    ψ.hasCompactSupport χ.hasCompactSupport
    (chartSourceFrozenHeatColumn_L2_ae A H hApos hHpos ψ χ t)
    htarget hsource hc hB hb u

end ArithCoh.Archimedean
