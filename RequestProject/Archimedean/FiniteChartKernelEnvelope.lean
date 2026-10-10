module

public import RequestProject.Archimedean.FiniteChartPlaneMeasure
public import RequestProject.Archimedean.HeatKernelMassSupProfile

/-! Entrywise genuine kernel envelopes give the envelope on the literal
counted disjoint union of chart planes, with its finite cardinality factor. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem measurable_finiteChartArrayAsKernel (K : FiniteChartArrayKernel I)
    (hK : ∀ i j, Measurable (fun v : ℝ × ℂ × ℂ => K v.1 i j v.2.1 v.2.2)) :
    Measurable (fun v : ℝ × (I × ℂ) × (I × ℂ) =>
      finiteChartArrayAsKernel I K v.1 v.2.1 v.2.2) := by
  have hm : Measurable (fun v : (I × I) × (ℝ × ℂ × ℂ) =>
      K v.2.1 v.1.1 v.1.2 v.2.2.1 v.2.2.2) :=
    measurable_from_prod_countable_right (fun ij => hK ij.1 ij.2)
  exact hm.comp (show Measurable (fun v : ℝ × (I × ℂ) × (I × ℂ) =>
    ((v.2.1.1, v.2.2.1), (v.1, v.2.1.2, v.2.2.2))) from by fun_prop)

theorem integrable_finiteChartPlane_of_slices (f : I × ℂ → ℂ)
    (hf : Measurable f) (hi : ∀ i, Integrable (fun z => f (i, z))) :
    Integrable f (finiteChartPlaneMeasure I) := by
  change Integrable f ((Measure.count : Measure I).prod (volume : Measure ℂ))
  exact (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hi, Integrable.of_finite⟩

theorem finiteChartArray_envelope (K : FiniteChartArrayKernel I) (p : ℝ → ℝ) (T : ℝ)
    (hp : ∀ t, 0 < t → t ≤ T → 0 ≤ p t)
    (hK : ∀ i j, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t x y => K t i j x y) p T) :
    MeasureHeatKernelEnvelope (finiteChartPlaneMeasure I) (finiteChartArrayAsKernel I K)
      (fun t => ((Fintype.card I : ℝ) + 1) * p t) T := by
  have hm := measurable_finiteChartArrayAsKernel I K (fun i j => (hK i j).measurable)
  have hrow (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (x : I × ℂ) :
      Integrable (fun y => finiteChartArrayAsKernel I K t x y) (finiteChartPlaneMeasure I) := by
    apply integrable_finiteChartPlane_of_slices I _
      (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    intro j
    exact (hK x.1 j).row_integrable t ht htT x.2
  have hcol (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (y : I × ℂ) :
      Integrable (fun x => finiteChartArrayAsKernel I K t x y) (finiteChartPlaneMeasure I) := by
    apply integrable_finiteChartPlane_of_slices I _
      (hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
    intro i
    exact (hK i y.1).column_integrable t ht htT y.2
  refine
    { measurable := hm
      nonneg := fun t ht htT => mul_nonneg (by positivity) (hp t ht htT)
      row_integrable := hrow
      column_integrable := hcol
      row_mass := ?_
      column_mass := ?_
      sup_bound := ?_ }
  · intro t ht htT x
    rw [integral_finiteChartPlaneMeasure I _ (hrow t ht htT x).norm]
    calc
      _ ≤ ∑ j : I, p t := Finset.sum_le_sum (fun j _ => (hK x.1 j).row_mass t ht htT x.2)
      _ = (Fintype.card I : ℝ) * p t := by simp
      _ ≤ ((Fintype.card I : ℝ) + 1) * p t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hp t ht htT)
  · intro t ht htT y
    rw [integral_finiteChartPlaneMeasure I _ (hcol t ht htT y).norm]
    calc
      _ ≤ ∑ i : I, p t := Finset.sum_le_sum (fun i _ => (hK i y.1).column_mass t ht htT y.2)
      _ = (Fintype.card I : ℝ) * p t := by simp
      _ ≤ ((Fintype.card I : ℝ) + 1) * p t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hp t ht htT)
  · intro t ht htT x y
    refine ((hK x.1 y.1).sup_bound t ht htT x.2 y.2).trans ?_
    apply div_le_div_of_nonneg_right _ ht.le
    calc
      p t = 1 * p t := (one_mul _).symm
      _ ≤ ((Fintype.card I : ℝ) + 1) * p t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hp t ht htT)

end ArithCoh.Archimedean
