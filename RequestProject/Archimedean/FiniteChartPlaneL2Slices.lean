module

public import RequestProject.Archimedean.FiniteChartPlaneMeasure
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! Counted-plane L² functions have actual coordinate slices in the
ordinary finite product of plane L² spaces. Their squared norms add
exactly; the projection into the ordinary product is contractive. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finiteChartPlane_memLp_slice
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) (i : I) :
    MemLp (fun z : ℂ => u (i, z)) 2 (volume : Measure ℂ) := by
  have hm := Measure.ae_count_iff.mp (Lp.aestronglyMeasurable u).prodMk_left i
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  exact Measure.ae_count_iff.mp hi.prod_right_ae i

def finiteChartPlaneL2Slice
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) (i : I) : Lp ℂ 2 (volume : Measure ℂ) :=
  (finiteChartPlane_memLp_slice I u i).toLp (fun z => u (i, z))

theorem finiteChartPlaneL2Slice_ae
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) (i : I) :
    (finiteChartPlaneL2Slice I u i : ℂ → ℂ) =ᵐ[volume] fun z => u (i, z) :=
  (finiteChartPlane_memLp_slice I u i).coeFn_toLp

theorem finiteChartPlaneL2Slice_norm_sq_sum
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) :
    ∑ i : I, ‖finiteChartPlaneL2Slice I u i‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [complexL2_norm_sq_integral u,
    integral_finiteChartPlaneMeasure I _
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u))]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [finiteChartPlaneL2Slice_ae I u i] with z hz
  rw [hz]

theorem finiteChartPlaneL2Slice_norm_le
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) (i : I) :
    ‖finiteChartPlaneL2Slice I u i‖ ≤ ‖u‖ := by
  have h := Finset.single_le_sum
    (f := fun j : I => ‖finiteChartPlaneL2Slice I u j‖ ^ 2)
    (fun j _ => sq_nonneg ‖finiteChartPlaneL2Slice I u j‖) (Finset.mem_univ i)
  rw [finiteChartPlaneL2Slice_norm_sq_sum] at h
  nlinarith [norm_nonneg (finiteChartPlaneL2Slice I u i), norm_nonneg u]

def finiteChartPlaneL2SliceLinear (i : I) :
    Lp ℂ 2 (finiteChartPlaneMeasure I) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) where
  toFun u := finiteChartPlaneL2Slice I u i
  map_add' u v := by
    apply Lp.ext
    have h := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)) i
    filter_upwards [finiteChartPlaneL2Slice_ae I (u + v) i,
      finiteChartPlaneL2Slice_ae I u i, finiteChartPlaneL2Slice_ae I v i,
      Lp.coeFn_add (finiteChartPlaneL2Slice I u i) (finiteChartPlaneL2Slice I v i), h]
      with z huv hu hv ha hp
    simpa only [Pi.add_apply] using
      huv.trans (hp.trans ((congrArg₂ (· + ·) hu hv).symm.trans ha.symm))
  map_smul' c u := by
    apply Lp.ext
    have h := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)) i
    filter_upwards [finiteChartPlaneL2Slice_ae I (c • u) i,
      finiteChartPlaneL2Slice_ae I u i,
      Lp.coeFn_smul c (finiteChartPlaneL2Slice I u i), h]
      with z hcu hu ha hp
    simpa only [Pi.smul_apply] using
      hcu.trans (hp.trans ((congrArg (c • ·) hu).symm.trans ha.symm))

def finiteChartPlaneL2SliceCLM (i : I) :
    Lp ℂ 2 (finiteChartPlaneMeasure I) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  (finiteChartPlaneL2SliceLinear I i).mkContinuous 1 (fun u => by
    simpa only [one_mul] using finiteChartPlaneL2Slice_norm_le I u i)

def finiteChartPlaneL2ToArray :
    Lp ℂ 2 (finiteChartPlaneMeasure I) →L[ℂ] (I → Lp ℂ 2 (volume : Measure ℂ)) :=
  ContinuousLinearMap.pi (finiteChartPlaneL2SliceCLM I)

theorem finiteChartPlaneL2ToArray_norm_le
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) :
    ‖finiteChartPlaneL2ToArray I u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
  intro i
  exact finiteChartPlaneL2Slice_norm_le I u i

end ArithCoh.Archimedean
