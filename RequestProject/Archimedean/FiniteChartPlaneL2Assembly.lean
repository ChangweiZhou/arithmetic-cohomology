module

public import RequestProject.Archimedean.FiniteChartPlaneL2Slices
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! The genuine counted-plane L² carrier is continuously linearly
equivalent to the finite chart product. The ordinary product norm is
retained, with an explicit finite cardinality bound. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finiteChartArray_memLp
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    MemLp (fun p : I × ℂ => u p.1 p.2) 2 (finiteChartPlaneMeasure I) := by
  classical
  have hi (i : I) : MemLp
      ({p : I × ℂ | p.1 = i}.indicator (fun p => u i p.2)) 2
      (finiteChartPlaneMeasure I) := by
    exact ((Lp.memLp (u i)).comp_snd (Measure.count : Measure I)).indicator
      (measurableSet_eq_fun measurable_fst measurable_const)
  have h := memLp_finset_sum Finset.univ (fun i _ => hi i)
  convert h using 1
  funext p
  simp [Set.indicator, eq_comm]

def finiteChartPlaneL2Assemble (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    Lp ℂ 2 (finiteChartPlaneMeasure I) :=
  (finiteChartArray_memLp I u).toLp (fun p => u p.1 p.2)

theorem finiteChartPlaneL2Assemble_ae
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    (finiteChartPlaneL2Assemble I u : I × ℂ → ℂ) =ᵐ[finiteChartPlaneMeasure I]
      fun p => u p.1 p.2 :=
  (finiteChartArray_memLp I u).coeFn_toLp

theorem finiteChartPlaneL2Slice_assemble
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) (i : I) :
    finiteChartPlaneL2Slice I (finiteChartPlaneL2Assemble I u) i = u i := by
  apply Lp.ext
  exact (finiteChartPlaneL2Slice_ae I _ i).trans
    (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (finiteChartPlaneL2Assemble_ae I u)) i)

theorem finiteChartPlaneL2Assemble_slices
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) :
    finiteChartPlaneL2Assemble I (finiteChartPlaneL2Slice I u) = u := by
  apply Lp.ext
  have hall : ∀ᵐ z : ℂ ∂volume, ∀ i : I, finiteChartPlaneL2Slice I u i z = u (i,z) :=
    ae_all_iff.2 (finiteChartPlaneL2Slice_ae I u)
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure I)) (ν := (volume : Measure ℂ))).ae hall
  filter_upwards [finiteChartPlaneL2Assemble_ae I (finiteChartPlaneL2Slice I u),hp]
    with p ha h
  exact ha.trans (h p.1)

theorem finiteChartPlaneL2Assemble_norm_sq
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    ‖finiteChartPlaneL2Assemble I u‖ ^ 2 = ∑ i : I, ‖u i‖ ^ 2 := by
  rw [← finiteChartPlaneL2Slice_norm_sq_sum]
  simp only [finiteChartPlaneL2Slice_assemble]

theorem finiteChartPlaneL2Assemble_norm_le
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    ‖finiteChartPlaneL2Assemble I u‖ ≤ ((Fintype.card I : ℝ) + 1) * ‖u‖ := by
  have hs : ∑ i : I, ‖u i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : I, ‖u‖ ^ 2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2)
      _ = _ := by simp
  rw [← finiteChartPlaneL2Assemble_norm_sq] at hs
  have hn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have hc : (Fintype.card I : ℝ) ≤ ((Fintype.card I : ℝ) + 1) ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)
  have hu := norm_nonneg u
  have hv := norm_nonneg (finiteChartPlaneL2Assemble I u)
  apply (sq_le_sq₀ hv (mul_nonneg (by positivity) hu)).mp
  simpa only [mul_pow] using hs.trans hh

def finiteChartPlaneL2AssembleLinear :
    (I → Lp ℂ 2 (volume : Measure ℂ)) →ₗ[ℂ] Lp ℂ 2 (finiteChartPlaneMeasure I) where
  toFun := finiteChartPlaneL2Assemble I
  map_add' u v := by
    apply Lp.ext
    have hall : ∀ᵐ z : ℂ ∂volume, ∀ i : I, (u + v) i z = u i z + v i z :=
      ae_all_iff.2 (fun i => Lp.coeFn_add (u i) (v i))
    have hp := (Measure.quasiMeasurePreserving_snd
      (μ := (Measure.count : Measure I)) (ν := (volume : Measure ℂ))).ae hall
    filter_upwards [finiteChartPlaneL2Assemble_ae I (u+v),
      finiteChartPlaneL2Assemble_ae I u, finiteChartPlaneL2Assemble_ae I v,
      Lp.coeFn_add (finiteChartPlaneL2Assemble I u) (finiteChartPlaneL2Assemble I v),hp]
      with p huv hu hv ha h
    simpa only [Pi.add_apply] using
      huv.trans ((h p.1).trans ((congrArg₂ (· + ·) hu hv).symm.trans ha.symm))
  map_smul' c u := by
    apply Lp.ext
    have hall : ∀ᵐ z : ℂ ∂volume, ∀ i : I, (c • u) i z = c • u i z :=
      ae_all_iff.2 (fun i => Lp.coeFn_smul c (u i))
    have hp := (Measure.quasiMeasurePreserving_snd
      (μ := (Measure.count : Measure I)) (ν := (volume : Measure ℂ))).ae hall
    filter_upwards [finiteChartPlaneL2Assemble_ae I (c • u),
      finiteChartPlaneL2Assemble_ae I u,
      Lp.coeFn_smul c (finiteChartPlaneL2Assemble I u),hp]
      with p hcu hu ha h
    simpa only [Pi.smul_apply] using
      hcu.trans ((h p.1).trans ((congrArg (c • ·) hu).symm.trans ha.symm))

def finiteChartPlaneL2FromArray :
    (I → Lp ℂ 2 (volume : Measure ℂ)) →L[ℂ] Lp ℂ 2 (finiteChartPlaneMeasure I) :=
  (finiteChartPlaneL2AssembleLinear I).mkContinuous ((Fintype.card I : ℝ) + 1)
    (finiteChartPlaneL2Assemble_norm_le I)

def finiteChartPlaneL2ArrayEquiv :
    Lp ℂ 2 (finiteChartPlaneMeasure I) ≃L[ℂ] (I → Lp ℂ 2 (volume : Measure ℂ)) where
  toLinearEquiv :=
    { toLinearMap := (finiteChartPlaneL2ToArray I).toLinearMap
      invFun := finiteChartPlaneL2Assemble I
      left_inv := finiteChartPlaneL2Assemble_slices I
      right_inv := fun u => funext (finiteChartPlaneL2Slice_assemble I u) }
  continuous_toFun := (finiteChartPlaneL2ToArray I).continuous
  continuous_invFun := (finiteChartPlaneL2FromArray I).continuous

end ArithCoh.Archimedean
