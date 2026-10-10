module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartL2DominatedConvergence
public import RequestProject.Archimedean.ChartL2
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! Genuine smooth compact tests approximating a continuous compact plane
coefficient. The approximants have a common compact support and uniform
bound, converge pointwise, and converge to its actual L2 class. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem exists_chartContinuousCompactTestApprox
    (f : ℂ → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (u : ChartL2) (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    ∃ B ≥ 0, ∃ S : Set ℂ, IsCompact S ∧
      ∃ a : ℕ → 𝓓((⊤ : Opens ℂ), ℂ),
        (∀ n, tsupport (a n) ⊆ S) ∧
        (∀ n x, ‖a n x‖ ≤ B) ∧
        (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) ∧
        Tendsto (fun n => chartTestL2 (a n)) atTop (𝓝 u) := by
  let β := chartCompactTargetCutoff (⊤ : Opens ℂ) (tsupport f) hfc (subset_univ _)
  have hβ : ∀ x, ‖(postcompComplex β) x‖ ≤ 1 := by
    intro x
    simpa only [postcompComplex_apply, Complex.norm_real] using
      chartCompactTargetCutoff_norm_le (⊤ : Opens ℂ) (tsupport f) hfc (subset_univ _) x
  have hβf (x : ℂ) : (postcompComplex β) x * f x = f x := by
    by_cases hx : x ∈ tsupport f
    · have he : β x = 1 := chartCompactTargetCutoff_eq_one
        (⊤ : Opens ℂ) (tsupport f) hfc (subset_univ _) hx
      simp only [postcompComplex_apply, he, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have huc : UniformContinuous f :=
    hf.uniformContinuous_of_tendsto_cocompact hfc.is_zero_at_infty
  choose g hg hgf using fun n : ℕ =>
    huc.exists_contDiff_dist_le (show 0 < (1 : ℝ) / ((n : ℝ)+1) by positivity)
  let a : ℕ → 𝓓((⊤ : Opens ℂ), ℂ) := fun n =>
    { toFun := fun x => (postcompComplex β) x * g n x
      contDiff' := (postcompComplex β).contDiff.mul (hg n)
      hasCompactSupport' := (postcompComplex β).hasCompactSupport.mul_right
      tsupport_subset' := subset_univ _ }
  have haS (n : ℕ) : tsupport (a n) ⊆ tsupport (postcompComplex β) := tsupport_mul_subset_left
  have herr (n : ℕ) (x : ℂ) : ‖a n x - f x‖ ≤ (1 : ℝ) / ((n : ℝ)+1) := by
    have he : a n x - f x = (postcompComplex β) x * (g n x - f x) := by
      change (postcompComplex β) x * g n x - f x = _
      rw [mul_sub, hβf]
    rw [he, norm_mul]
    calc
      _ ≤ 1 * ‖g n x - f x‖ := mul_le_mul_of_nonneg_right (hβ x) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul, dist_eq_norm] using (hgf n x).le
  have hlim (x : ℂ) : Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => herr n x)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B₀,hB₀⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  let B : ℝ := max 0 B₀ + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hfB (x : ℂ) : ‖f x‖ ≤ max 0 B₀ := by
    by_cases hx : x ∈ tsupport f
    · exact (hB₀ x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_left _ _
  have haB (n : ℕ) (x : ℂ) : ‖a n x‖ ≤ B := by
    have hε : (1 : ℝ) / ((n : ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
      norm_num
    calc
      _ ≤ ‖a n x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 : ℝ) / ((n : ℝ)+1) + max 0 B₀ := add_le_add (herr n x) (hfB x)
      _ ≤ B := by dsimp only [B]; linarith
  let S := tsupport (postcompComplex β)
  have hS : IsCompact S := (postcompComplex β).hasCompactSupport
  let W : ℂ → ℝ := S.indicator (fun _ => B)
  have hWi : Integrable (fun x => W x ^ 2) := by
    have hi : Integrable (S.indicator (fun _ : ℂ => B ^ 2)) :=
      (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
    convert hi using 1
    funext x
    by_cases hx : x ∈ S
    · simp only [W, indicator_of_mem hx]
    · simp only [W, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hWa (n : ℕ) (x : ℂ) : ‖a n x‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simpa only [W, indicator_of_mem hx] using haB n x
    · have hz : a n x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (haS n hy))
      simp only [W, indicator_of_notMem hx, hz, norm_zero, le_refl]
  have hWf (x : ℂ) : ‖f x‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simp only [W, indicator_of_mem hx]
      exact (hfB x).trans (by dsimp only [B]; linarith)
    · have hz : (postcompComplex β) x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hfzero : f x = 0 := by simpa only [hz, zero_mul] using (hβf x).symm
      simp only [W, indicator_of_notMem hx, hfzero, norm_zero, le_refl]
  refine ⟨B,hB,S,hS,a,haS,haB,hlim,?_⟩
  exact tendsto_planeL2_of_dominated_representatives (fun n => chartTestL2 (a n)) u
    (fun n x => a n x) f (fun n => coeFn_chartTestL2 (a n)) hu W hWi
    (Eventually.of_forall fun n => Eventually.of_forall (hWa n))
    (Eventually.of_forall hWf) (Eventually.of_forall hlim)

end ArithCoh.Archimedean
