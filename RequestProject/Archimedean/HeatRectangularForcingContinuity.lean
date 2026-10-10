module

public import RequestProject.Archimedean.ChartHeatTimeBeta
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

/-! Scalar continuity of a genuine rectangular heat-forcing convolution.
For each interior time the spatial integral has a finite-support dominator.
After spatial integration, the uniform left row mass leaves the integrable
right half-power profile. No continuity of the time convolution is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

variable {X Y Z : Type*}
  [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
  [TopologicalSpace Y] [FirstCountableTopology Y] [MeasurableSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z]
  (μ : Measure Z) [SFinite μ]

theorem continuous_rectangular_heat_forcing
    (K : ℝ → X → Z → ℂ) (F : ℝ → Z → Y → ℂ)
    {t M N : ℝ} {S : Set Z} (ht : 0 < t) (hN : 0 ≤ N)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤)
    (hKm : Measurable (fun p : ℝ × X × Z => K p.1 p.2.1 p.2.2))
    (hFm : Measurable (fun p : ℝ × Z × Y => F p.1 p.2.1 p.2.2))
    (hKc : ∀ s ∈ Ioo 0 t, Continuous (fun p : X × Z => K (t-s) p.1 p.2))
    (hFc : ∀ s ∈ Ioo 0 t, Continuous (fun p : Z × Y => F s p.1 p.2))
    (hKsup : ∀ s ∈ Ioo 0 t, ∃ B ≥ 0, ∀ x z, ‖K (t-s) x z‖ ≤ B)
    (hFbound : ∀ s ∈ Ioo 0 t, ∀ z y, ‖F s z y‖ ≤ N/Real.sqrt s)
    (hKint : ∀ s ∈ Ioo 0 t, ∀ x, Integrable (K (t-s) x) μ)
    (hKmass : ∀ s ∈ Ioo 0 t, ∀ x, (∫ z, ‖K (t-s) x z‖ ∂μ) ≤ M)
    (hFsupport : ∀ s ∈ Ioo 0 t, ∀ z y, z ∉ S → F s z y = 0) :
    Continuous (fun p : X × Y => ∫ s in Ioo 0 t,
      ∫ z, K (t-s) p.1 z * F s z p.2 ∂μ) := by
  let V : (X × Y) → ℝ → ℂ := fun p s => ∫ z, K (t-s) p.1 z * F s z p.2 ∂μ
  have hVm (p : X × Y) : AEStronglyMeasurable (V p) (volume.restrict (Ioo 0 t)) := by
    have hm : Measurable (fun q : ℝ × Z => K (t-q.1) p.1 q.2 * F q.1 q.2 p.2) :=
      (hKm.comp (show Measurable (fun q : ℝ × Z => (t-q.1,p.1,q.2)) from by fun_prop)).mul
        (hFm.comp (show Measurable (fun q : ℝ × Z => (q.1,q.2,p.2)) from by fun_prop))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hVc (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (fun p : X × Y => V p s) := by
    obtain ⟨B,hB,hKB⟩ := hKsup s hs
    let W : (X × Y) → Z → ℂ := fun p z => K (t-s) p.1 z * F s z p.2
    have hm (p : X × Y) : AEStronglyMeasurable (W p) (μ.restrict S) :=
      ((hKm.comp (show Measurable (fun z : Z => (t-s,p.1,z)) from by fun_prop)).mul
        (hFm.comp (show Measurable (fun z : Z => (s,z,p.2)) from by fun_prop))).aestronglyMeasurable
    have hc (z : Z) : Continuous (fun p : X × Y => W p z) :=
      ((hKc s hs).comp (continuous_fst.prodMk continuous_const)).mul
        ((hFc s hs).comp (continuous_const.prodMk continuous_snd))
    have hb (p : X × Y) (z : Z) : ‖W p z‖ ≤ B*(N/Real.sqrt s) := by
      change ‖K (t-s) p.1 z * F s z p.2‖ ≤ B*(N/Real.sqrt s)
      rw [norm_mul]
      exact mul_le_mul (hKB p.1 z) (hFbound s hs z p.2) (norm_nonneg _) hB
    have hi : Continuous (fun p : X × Y => ∫ z in S, W p z ∂μ) :=
      continuous_of_dominated hm (fun p => Eventually.of_forall (hb p))
        (integrableOn_const hfinite : IntegrableOn (fun _ : Z => B*(N/Real.sqrt s)) S μ)
        (Eventually.of_forall hc)
    have he : (fun p : X × Y => V p s) = fun p => ∫ z in S, W p z ∂μ := by
      funext p
      change (∫ z, W p z ∂μ) = ∫ z in S, W p z ∂μ
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      change K (t-s) p.1 z * F s z p.2 = 0
      rw [hFsupport s hs z p.2 hz,mul_zero]
    rw [he]
    exact hi
  have hVbound (p : X × Y) (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖V p s‖ ≤ (M*N)*(Real.sqrt s)⁻¹ := by
    calc
      _ ≤ ∫ z, ‖K (t-s) p.1 z‖*(N/Real.sqrt s) ∂μ := by
        apply norm_integral_le_of_norm_le ((hKint s hs p.1).norm.mul_const _)
        exact Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hFbound s hs z p.2) (norm_nonneg _)
      _ = (∫ z, ‖K (t-s) p.1 z‖ ∂μ)*(N/Real.sqrt s) := integral_mul_const _ _
      _ ≤ M*(N/Real.sqrt s) := mul_le_mul_of_nonneg_right (hKmass s hs p.1) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  exact continuous_of_dominated hVm
    (fun p => ae_restrict_of_forall_mem measurableSet_Ioo (hVbound p))
    ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (M*N))
    (ae_restrict_of_forall_mem measurableSet_Ioo hVc)

end ArithCoh.Archimedean
