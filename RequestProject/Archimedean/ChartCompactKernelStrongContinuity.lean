module

public import RequestProject.Archimedean.ChartL2DominatedConvergence

/-! Positive-time continuity of compact integral operators from the literal
kernel and a locally uniform pointwise bound. The L2 proof integrates actual
columns, then applies dominated convergence on the fixed receiving support. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem continuousAt_planeL2_compact_kernel
    (K : ℝ → ℂ → ℂ → ℂ) (U : ℝ → Lp ℂ 2 (volume : Measure ℂ))
    (f : Lp ℂ 2 (volume : Measure ℂ)) (S T : Set ℂ)
    (hS : IsCompact S) (hT : IsCompact T)
    (hK : Measurable (fun p : ℝ × ℂ × ℂ => K p.1 p.2.1 p.2.2))
    (hsource : ∀ t x y, y ∉ T → K t x y = 0)
    (htarget : ∀ t x y, x ∉ S → K t x y = 0)
    (hU : ∀ t, (U t : ℂ → ℂ) =ᵐ[volume] fun x => ∫ y : ℂ, K t x y * f y)
    {t₀ B : ℝ} (hB : 0 ≤ B)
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
  have hp (t : ℝ) (ht : ∀ x y, ‖K t x y‖ ≤ B) (x y : ℂ) :
      ‖K t x y * f y‖ ≤ G y := by
    by_cases hy : y ∈ T
    · simp only [G, Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (ht x y) (norm_nonneg _)
    · simp only [G, Set.indicator_of_notMem hy, hsource t x y hy,
        zero_mul, norm_zero, mul_zero, le_refl]
  let F : ℝ → ℂ → ℂ := fun t x => ∫ y : ℂ, K t x y * f y
  have hFm (t : ℝ) (x : ℂ) : AEStronglyMeasurable (fun y : ℂ => K t x y * f y) := by
    exact ((hK.comp (show Measurable (fun y : ℂ => (t, x, y)) from by fun_prop)).aestronglyMeasurable).mul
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
  have hFb (t : ℝ) (ht : ∀ x y, ‖K t x y‖ ≤ B) (x : ℂ) : ‖F t x‖ ≤ W x := by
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

end ArithCoh.Archimedean
