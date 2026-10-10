module

public import RequestProject.Archimedean.ChartL2DominatedConvergence
public import RequestProject.Archimedean.ChartL2KernelColumnIntegral
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! Actual compact Schur columns give Bochner formulas on every plane L2
input. Continuity, Bochner integrability, and the absolute scalar Fubini
premise are all derived from the fixed compact supports and kernel bound. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem exists_bound_compact_kernel (K : ℂ → ℂ → ℂ) (S T : Set ℂ)
    (hS : IsCompact S) (hT : IsCompact T)
    (hcont : Continuous (fun p : ℂ × ℂ => K p.1 p.2))
    (htarget : ∀ x y, x ∉ S → K x y = 0)
    (hsource : ∀ x y, y ∉ T → K x y = 0) :
    ∃ B ≥ 0, ∀ x y, ‖K x y‖ ≤ B := by
  obtain ⟨b, hb⟩ := (hS.prod hT).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  intro x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · exact (hb (x, y) ⟨hx, hy⟩).trans (le_max_right _ _)
    · rw [hsource x y hy, norm_zero]
      exact le_max_left _ _
  · rw [htarget x y hx, norm_zero]
    exact le_max_left _ _

theorem integrable_compactIndicator_planeL2_norm
    (T : Set ℂ) (hT : IsCompact T) (u : Lp ℂ 2 (volume : Measure ℂ)) :
    Integrable (T.indicator (fun y => ‖u y‖)) := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict T) :=
    isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  apply (integrable_indicator_iff hT.measurableSet).mpr
  exact MemLp.integrable (by norm_num) ((Lp.memLp u).restrict T).norm

theorem continuous_planeL2_compact_columns
    (K : ℂ → ℂ → ℂ) (F : ℂ → Lp ℂ 2 (volume : Measure ℂ))
    (S : Set ℂ) (hS : IsCompact S)
    (hF : ∀ y, (F y : ℂ → ℂ) =ᵐ[volume] fun x => K x y)
    (htarget : ∀ x y, x ∉ S → K x y = 0)
    (hcont : Continuous (fun p : ℂ × ℂ => K p.1 p.2))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖K x y‖ ≤ B) :
    Continuous F := by
  let W : ℂ → ℝ := S.indicator (fun _ => B)
  have hWi : Integrable (fun x => W x ^ 2) := by
    have hi : Integrable (S.indicator (fun _ : ℂ => B ^ 2)) :=
      (integrable_indicator_iff hS.measurableSet).mpr
        (integrableOn_const hS.measure_lt_top.ne)
    convert hi using 1
    funext x
    by_cases hx : x ∈ S
    · simp only [W, Set.indicator_of_mem hx]
    · simp only [W, Set.indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hb (y x : ℂ) : ‖K x y‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simpa only [W, Set.indicator_of_mem hx] using hbound x y
    · simp only [W, Set.indicator_of_notMem hx, htarget x y hx, norm_zero, le_refl]
  apply continuous_iff_continuousAt.mpr
  intro y
  exact tendsto_planeL2_of_dominated_representatives F (F y)
    (fun z x => K x z) (fun x => K x y) hF (hF y) W hWi
    (Eventually.of_forall (fun z => Eventually.of_forall (hb z)))
    (Eventually.of_forall (hb y))
    (Eventually.of_forall (fun x =>
      (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt))

theorem exists_norm_bound_planeL2_compact_columns
    (K : ℂ → ℂ → ℂ) (F : ℂ → Lp ℂ 2 (volume : Measure ℂ))
    (S : Set ℂ) (hS : IsCompact S)
    (hF : ∀ y, (F y : ℂ → ℂ) =ᵐ[volume] fun x => K x y)
    (htarget : ∀ x y, x ∉ S → K x y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖K x y‖ ≤ B) :
    ∃ M ≥ 0, ∀ y, ‖F y‖ ≤ M := by
  let W : ℂ → ℂ := S.indicator (fun _ => (B : ℂ))
  have hW : MemLp W 2 (volume : Measure ℂ) :=
    memLp_indicator_const 2 hS.measurableSet _ (Or.inr hS.measure_lt_top.ne)
  let w := hW.toLp W
  refine ⟨‖w‖, norm_nonneg _, ?_⟩
  intro y
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hF y, hW.coeFn_toLp] with x hx hw
  rw [hx, hw]
  by_cases hs : x ∈ S
  · simpa only [W, Set.indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
      using hbound x y
  · simp only [W, Set.indicator_of_notMem hs, htarget x y hs, norm_zero, le_refl]

theorem integrable_planeL2_compact_columns
    (K : ℂ → ℂ → ℂ) (F : ℂ → Lp ℂ 2 (volume : Measure ℂ))
    (S T : Set ℂ) (hS : IsCompact S) (hT : IsCompact T)
    (hF : ∀ y, (F y : ℂ → ℂ) =ᵐ[volume] fun x => K x y)
    (htarget : ∀ x y, x ∉ S → K x y = 0)
    (hsource : ∀ x y, y ∉ T → K x y = 0)
    (hcont : Continuous (fun p : ℂ × ℂ => K p.1 p.2))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖K x y‖ ≤ B)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    Integrable (fun y : ℂ => u y • F y) := by
  have hFc := continuous_planeL2_compact_columns K F S hS hF htarget hcont hB hbound
  obtain ⟨M, hM, hm⟩ := exists_norm_bound_planeL2_compact_columns K F S hS hF htarget hB hbound
  have hFi : Integrable (fun y => M * T.indicator (fun z => ‖u z‖) y) :=
    (integrable_compactIndicator_planeL2_norm T hT u).const_mul M
  apply hFi.mono' ((Lp.aestronglyMeasurable u).smul hFc.aestronglyMeasurable)
  exact Eventually.of_forall (fun y => by
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, norm_smul]
      exact (mul_le_mul_of_nonneg_left (hm y) (norm_nonneg _)).trans_eq (mul_comm _ _)
    · have hzero : F y = 0 := by
        apply Lp.ext
        filter_upwards [hF y, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with x hx hz
        rw [hx, hz, hsource x y hy, Pi.zero_apply]
      simp only [Set.indicator_of_notMem hy, hzero, smul_zero, norm_zero, mul_zero, le_refl])

theorem integrable_inner_compact_kernel_planeL2
    (K : ℂ → ℂ → ℂ) (S T : Set ℂ) (hS : IsCompact S) (hT : IsCompact T)
    (hK : Measurable (fun p : ℂ × ℂ => K p.1 p.2))
    (htarget : ∀ x y, x ∉ S → K x y = 0)
    (hsource : ∀ x y, y ∉ T → K x y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖K x y‖ ≤ B)
    (u v : Lp ℂ 2 (volume : Measure ℂ)) :
    Integrable (fun p : ℂ × ℂ => inner ℂ (v p.2) (K p.2 p.1 * u p.1))
      ((volume : Measure ℂ).prod volume) := by
  have hi := ((integrable_compactIndicator_planeL2_norm T hT u).mul_prod
    (integrable_compactIndicator_planeL2_norm S hS v)).const_mul B
  apply hi.mono'
  · exact (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).inner
      ((hK.comp measurable_swap).mul
        ((Lp.stronglyMeasurable u).measurable.comp measurable_fst))).aestronglyMeasurable
  · exact Eventually.of_forall (fun p => by
      by_cases hy : p.1 ∈ T
      · by_cases hx : p.2 ∈ S
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
          calc
            _ ≤ ‖v p.2‖ * ‖K p.2 p.1 * u p.1‖ := norm_inner_le_norm _ _
            _ = ‖v p.2‖ * (‖K p.2 p.1‖ * ‖u p.1‖) := by rw [norm_mul]
            _ ≤ ‖v p.2‖ * (B * ‖u p.1‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbound p.2 p.1) (norm_nonneg _)) (norm_nonneg _)
            _ = _ := by ring
        · simp only [Set.indicator_of_notMem hx, htarget p.2 p.1 hx, zero_mul,
            inner_zero_right, norm_zero, mul_zero, le_refl]
      · simp only [Set.indicator_of_notMem hy, hsource p.2 p.1 hy, zero_mul,
          inner_zero_right, norm_zero, mul_zero, le_refl])

theorem compactSchur_operator_eq_integral_columns
    (E : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (F : ℂ → Lp ℂ 2 (volume : Measure ℂ)) (S T : Set ℂ)
    (hS : IsCompact S) (hT : IsCompact T)
    (hF : ∀ y, (F y : ℂ → ℂ) =ᵐ[volume] fun x => E.kernel x y)
    (htarget : ∀ x y, x ∉ S → E.kernel x y = 0)
    (hsource : ∀ x y, y ∉ T → E.kernel x y = 0)
    (hcont : Continuous (fun p : ℂ × ℂ => E.kernel p.1 p.2))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖E.kernel x y‖ ≤ B)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    E.operator u = ∫ y : ℂ, u y • F y := by
  symm
  apply chartL2_integral_columns_eq (fun y => u y • F y)
    (fun y x => E.kernel x y * u y) (E.operator u)
    (integrable_planeL2_compact_columns E.kernel F S T hS hT hF htarget hsource hcont hB hbound u)
  · exact Eventually.of_forall (fun y => by
      filter_upwards [Lp.coeFn_smul (u y) (F y), hF y] with x hx hfx
      rw [hx, Pi.smul_apply, smul_eq_mul, hfx, mul_comm])
  · exact E.kernel_apply_integrable u
  · exact E.coeFn_toL2 u
  · exact fun v => integrable_inner_compact_kernel_planeL2 E.kernel S T hS hT E.measurable
      htarget hsource hB hbound u v

end ArithCoh.Archimedean
