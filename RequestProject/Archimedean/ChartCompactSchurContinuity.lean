module

public import RequestProject.Archimedean.ChartL2DominatedConvergence
public import RequestProject.Archimedean.ChartL2
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! Fresh compact-parameter adaptation using the accepted representative DCT.
A continuous compact-parameter family of genuine plane Schur kernels,
with fixed compact spatial supports, acts continuously on every L2 input.
The dominating constant is obtained from the actual compact kernel image. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

private theorem continuousAt_planeL2_compact_kernel_family
    {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    (K : ι → ℂ → ℂ → ℂ) (U : ι → Lp ℂ 2 (volume : Measure ℂ))
    (f : Lp ℂ 2 (volume : Measure ℂ)) (S T : Set ℂ)
    (hS : IsCompact S) (hT : IsCompact T)
    (hK : ∀ i, Measurable (fun p : ℂ × ℂ => K i p.1 p.2))
    (hsource : ∀ t x y, y ∉ T → K t x y = 0)
    (htarget : ∀ t x y, x ∉ S → K t x y = 0)
    (hU : ∀ t, (U t : ℂ → ℂ) =ᵐ[volume] fun x => ∫ y : ℂ, K t x y * f y)
    {t₀ : ι} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ᶠ t in 𝓝 t₀, ∀ x y, ‖K t x y‖ ≤ B)
    (hbound₀ : ∀ x y, ‖K t₀ x y‖ ≤ B)
    (hcont : ∀ x y, ContinuousAt (fun t => K t x y) t₀) :
    ContinuousAt U t₀ := by
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict T) :=
    isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  let G : ℂ → ℝ := fun y => B * T.indicator (fun z => ‖f z‖) y
  have hfi : IntegrableOn (fun y => ‖f y‖) T :=
    MemLp.integrable (by norm_num) ((Lp.memLp f).restrict T).norm
  have hGi : Integrable G :=
    ((integrable_indicator_iff hT.measurableSet).mpr hfi).const_mul B
  have hp (t : ι) (ht : ∀ x y, ‖K t x y‖ ≤ B) (x y : ℂ) :
      ‖K t x y * f y‖ ≤ G y := by
    by_cases hy : y ∈ T
    · simp only [G, Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (ht x y) (norm_nonneg _)
    · simp only [G, Set.indicator_of_notMem hy, hsource t x y hy,
        zero_mul, norm_zero, mul_zero, le_refl]
  let F : ι → ℂ → ℂ := fun t x => ∫ y : ℂ, K t x y * f y
  have hFm (t : ι) (x : ℂ) : AEStronglyMeasurable (fun y : ℂ => K t x y * f y) := by
    exact (((hK t).comp (show Measurable (fun y : ℂ => (x, y)) from by fun_prop)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  have hFc (x : ℂ) : ContinuousAt (fun t => F t x) t₀ := by
    exact tendsto_integral_filter_of_dominated_convergence G
      (Eventually.of_forall (fun t => hFm t x))
      (hbound.mono (fun t ht => Eventually.of_forall (fun y => hp t ht x y))) hGi
      (Eventually.of_forall (fun y => (hcont x y).mul continuousAt_const))
  let M : ℝ := ∫ y : ℂ, G y
  let W : ℂ → ℝ := S.indicator (fun _ => M)
  have hWi : Integrable (fun x => W x ^ 2) := by
    have hi : Integrable (S.indicator (fun _ : ℂ => M ^ 2)) :=
      (integrable_indicator_iff hS.measurableSet).mpr
        (integrableOn_const hS.measure_lt_top.ne)
    convert hi using 1
    funext x
    by_cases hx : x ∈ S
    · simp only [W, Set.indicator_of_mem hx]
    · simp only [W, Set.indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hFb (t : ι) (ht : ∀ x y, ‖K t x y‖ ≤ B) (x : ℂ) : ‖F t x‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simp only [W, Set.indicator_of_mem hx]
      exact norm_integral_le_of_norm_le hGi (Eventually.of_forall (fun y => hp t ht x y))
    · have he : F t x = 0 := by
        simp only [F, htarget t x _ hx, zero_mul, integral_zero]
      simp only [he, W, Set.indicator_of_notMem hx, norm_zero, le_refl]
  exact tendsto_planeL2_of_dominated_representatives U (U t₀) F (F t₀)
    hU (hU t₀) W hWi
    (hbound.mono (fun t ht => Eventually.of_forall (hFb t ht)))
    (Eventually.of_forall (hFb t₀ hbound₀)) (Eventually.of_forall hFc)


theorem continuous_chartCompactSchur_apply
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [FirstCountableTopology ι]
    (S : ι → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (hc : Continuous (fun p : ι × ℂ × ℂ => (S p.1).kernel p.2.1 p.2.2))
    {U V : Set ℂ} (hU : IsCompact U) (hV : IsCompact V)
    (hsource : ∀ i y, y ∉ V → ∀ x, (S i).kernel x y = 0)
    (htarget : ∀ i x, x ∉ U → ∀ y, (S i).kernel x y = 0)
    (u : ChartL2) : Continuous (fun i => (S i).operator u) := by
  have hcompact : IsCompact ((univ : Set ι) ×ˢ (U ×ˢ V)) :=
    isCompact_univ.prod (hU.prod hV)
  obtain ⟨B, hb⟩ := hcompact.bddAbove_image hc.norm.continuousOn
  have hbound (i : ι) (x y : ℂ) : ‖(S i).kernel x y‖ ≤ max B 0 := by
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ V
      · have hp : (i, x, y) ∈ ((univ : Set ι) ×ˢ (U ×ˢ V)) :=
          ⟨mem_univ i, hx, hy⟩
        exact (hb (mem_image_of_mem
          (fun p : ι × ℂ × ℂ => ‖(S p.1).kernel p.2.1 p.2.2‖) hp)).trans
          (le_max_left _ _)
      · rw [hsource i y hy x, norm_zero]
        exact le_max_right _ _
    · rw [htarget i x hx y, norm_zero]
      exact le_max_right _ _
  apply continuous_iff_continuousAt.mpr
  intro i
  apply continuousAt_planeL2_compact_kernel_family
    (fun j => (S j).kernel) (fun j => (S j).operator u) u U V hU hV
    (fun j => (S j).measurable)
    (fun j x y hy => hsource j y hy x)
    (fun j x y hx => htarget j x hx y)
    (fun j => (S j).coeFn_toL2 u) (le_max_right B 0)
    (Eventually.of_forall hbound) (hbound i)
  intro x y
  exact (hc.comp (show Continuous (fun j : ι => (j, x, y)) from by fun_prop)).continuousAt

end ArithCoh.Archimedean
