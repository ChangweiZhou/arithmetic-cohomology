module

public import RequestProject.Archimedean.FiniteChartKernelEnvelope
public import RequestProject.Archimedean.FiniteChartSchurMatrix

/-! A counted-plane envelope restricts to every literal coordinate entry.
The underlying operator carrier remains the ordinary finite product. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem heatKernelEnvelope_restrict_time {K : ℝ → X → X → ℂ} {p : ℝ → ℝ} {T τ : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hτ : τ ≤ T) :
    MeasureHeatKernelEnvelope μ K p τ where
  measurable := hK.measurable
  nonneg := fun t ht htτ => hK.nonneg t ht (htτ.trans hτ)
  row_integrable := fun t ht htτ => hK.row_integrable t ht (htτ.trans hτ)
  column_integrable := fun t ht htτ => hK.column_integrable t ht (htτ.trans hτ)
  row_mass := fun t ht htτ => hK.row_mass t ht (htτ.trans hτ)
  column_mass := fun t ht htτ => hK.column_mass t ht (htτ.trans hτ)
  sup_bound := fun t ht htτ => hK.sup_bound t ht (htτ.trans hτ)

theorem finiteChartKernelEnvelope_entry
    (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {K : ℝ → (I × ℂ) → (I × ℂ) → ℂ} {p : ℝ → ℝ} {T : ℝ}
    (hK : MeasureHeatKernelEnvelope (finiteChartPlaneMeasure I) K p T) (i j : I) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun t x y => K t (i, x) (j, y)) p T where
  measurable := hK.measurable.comp
    (show Measurable (fun v : ℝ × ℂ × ℂ => (v.1, (i, v.2.1), (j, v.2.2))) from by fun_prop)
  nonneg := hK.nonneg
  row_integrable := fun t ht htT x =>
    Measure.ae_count_iff.mp (hK.row_integrable t ht htT (i, x)).prod_right_ae j
  column_integrable := fun t ht htT y =>
    Measure.ae_count_iff.mp (hK.column_integrable t ht htT (j, y)).prod_right_ae i
  row_mass := by
    intro t ht htT x
    refine le_trans ?_ (hK.row_mass t ht htT (i, x))
    rw [integral_finiteChartPlaneMeasure I _ (hK.row_integrable t ht htT (i, x)).norm]
    exact Finset.single_le_sum (f := fun k : I => ∫ y : ℂ, ‖K t (i, x) (k, y)‖)
      (fun k _ => integral_nonneg (fun y : ℂ => norm_nonneg (K t (i, x) (k, y))))
      (Finset.mem_univ j)
  column_mass := by
    intro t ht htT y
    refine le_trans ?_ (hK.column_mass t ht htT (j, y))
    rw [integral_finiteChartPlaneMeasure I _ (hK.column_integrable t ht htT (j, y)).norm]
    exact Finset.single_le_sum (f := fun k : I => ∫ x : ℂ, ‖K t (k, x) (j, y)‖)
      (fun k _ => integral_nonneg (fun x : ℂ => norm_nonneg (K t (k, x) (j, y))))
      (Finset.mem_univ i)
  sup_bound := fun t ht htT x y => hK.sup_bound t ht htT (i, x) (j, y)

theorem finiteChartSchurMatrix_apply_single
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (i j : I) (u : Lp ℂ 2 (volume : Measure ℂ)) :
    finiteChartSchurMatrix S (Pi.single j u) i = (S i j).operator u := by
  rw [finiteChartSchurMatrix_apply]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    simp [Pi.single_apply, hkj, Ne.symm hkj]
  · simp

end ArithCoh.Archimedean
