module

public import RequestProject.Archimedean.HeatKernelMassSupProfile

/-! Enlarging an actual envelope profile preserves its proved integrability
and mass/supremum bounds. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem measureHeatKernelEnvelope_mono_profile {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {K : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T : ℝ}
    (h : MeasureHeatKernelEnvelope μ K p T)
    (hpq : ∀ t, 0 < t → t ≤ T → p t ≤ q t) :
    MeasureHeatKernelEnvelope μ K q T where
  measurable := h.measurable
  nonneg := fun t ht htT => (h.nonneg t ht htT).trans (hpq t ht htT)
  row_integrable := h.row_integrable
  column_integrable := h.column_integrable
  row_mass := fun t ht htT x => (h.row_mass t ht htT x).trans (hpq t ht htT)
  column_mass := fun t ht htT y => (h.column_mass t ht htT y).trans (hpq t ht htT)
  sup_bound := fun t ht htT x y => (h.sup_bound t ht htT x y).trans
    (div_le_div_of_nonneg_right (hpq t ht htT) ht.le)

end ArithCoh.Archimedean
