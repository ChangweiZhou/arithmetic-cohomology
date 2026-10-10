module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Order.Compact

/-!
# Uniform Taylor remainders constructed from smooth chart data

Fresh reconstruction check: imports narrowed to Mathlib. The saved rescue
source remains unchanged; this file has no inherited acceptance receipt.

On a closed coordinate disk, smoothness and compactness supply the derivative
bounds.  No Taylor remainder bound is an input.  The cubic estimate applies
in particular to the actual area coefficient and logarithmic line coefficient.
-/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform quadratic first-order Taylor remainder on an actual compact disk. -/
theorem exists_chartHeatFirstOrderTaylorBound {Ω : Opens ℂ} {f : ℂ → E}
    (hf : ContDiffOn ℝ ∞ f Ω) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hd (z : ℂ) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ f)) Ω := by
    intro z hz
    exact ((hd z hz).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hddn : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ f) z‖) Ω :=
    (@continuous_norm (ℂ →L[ℝ] ℂ →L[ℝ] E) _).comp_continuousOn hdd
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ R).bddAbove_image (hddn.mono hKΩ)
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C :=
    (hB (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hLip : ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z (hKΩ hz)).differentiableAt (by simp))
      hbound
      (convex_closedBall z₀ R) hx hy
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  let S := closedBall z₀ R ∩ closedBall x ‖y - x‖
  have hxS : x ∈ S := ⟨hx, by simp [norm_nonneg]⟩
  have hyS : y ∈ S := ⟨hy, by simp [dist_eq_norm]⟩
  have hb : ∀ z ∈ S, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    exact (hLip x hx z hz.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) hC)
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz.1))).differentiableAt
      (by simp)) hb
    ((convex_closedBall z₀ R).inter (convex_closedBall x ‖y - x‖)) hxS hyS
  simpa only [pow_two, mul_assoc] using he

/-- The derivative of the genuine symmetric quadratic jet. -/
theorem hasFDerivAt_chartHeatQuadraticJet
    (B : ℂ →L[ℝ] ℂ →L[ℝ] E) (hB : ∀ v w, B v w = B w v) (x z : ℂ) :
    HasFDerivAt (fun y : ℂ => (1 / 2 : ℝ) • B (y - x) (y - x))
      (B (z - x)) z := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const x
  have hd := ((B.hasFDerivAt.comp z hi).clm_apply hi).const_smul (1 / 2 : ℝ)
  convert hd using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, id_eq]
  rw [hB w (z - x)]
  module

/-- A uniform cubic second-order Taylor remainder, obtained from the actual
third derivatives through compactness and the mean-value theorem. -/
theorem exists_chartHeatSecondOrderTaylorBound {Ω : Opens ℂ} {f : ℂ → E}
    (hf : ContDiffOn ℝ ∞ f Ω) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖f y - f x - fderiv ℝ f x (y - x) -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)‖ ≤
          C * ‖y - x‖ ^ 3 := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := by
    intro z hz
    exact ((hf.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  obtain ⟨C, hC, hb⟩ := exists_chartHeatFirstOrderTaylorBound hd hKΩ
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  let B := fderiv ℝ (fderiv ℝ f) x
  have hsym : ∀ v w, B v w = B w v :=
    (hf.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx))).isSymmSndFDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using
        (show (2 : WithTop ℕ∞) ≤ ∞ by decide))
  let g : ℂ → E := fun z => f z - f x - fderiv ℝ f x (z - x) -
    (1 / 2 : ℝ) • B (z - x) (z - x)
  let g' : ℂ → ℂ →L[ℝ] E := fun z => fderiv ℝ f z - fderiv ℝ f x - B (z - x)
  have hg (z : ℂ) (hz : z ∈ closedBall z₀ R) : HasFDerivAt g (g' z) z := by
    have hl : HasFDerivAt (fun w => fderiv ℝ f x (w - x)) (fderiv ℝ f x) z := by
      simpa only [ContinuousLinearMap.comp_id] using
        (fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (((hf.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt
      (by simp)).hasFDerivAt.sub_const (f x)).sub hl |>.sub
        (hasFDerivAt_chartHeatQuadraticJet B hsym x z)
  let S := closedBall z₀ R ∩ closedBall x ‖y - x‖
  have hxS : x ∈ S := ⟨hx, by simp [norm_nonneg]⟩
  have hyS : y ∈ S := ⟨hy, by simp [dist_eq_norm]⟩
  have hgb : ∀ z ∈ S, ‖g' z‖ ≤ C * ‖y - x‖ ^ 2 := by
    intro z hz
    apply (hb x hx z hz.1).trans
    gcongr
    simpa [dist_eq_norm] using hz.2
  have he := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hg z hz.1).hasFDerivWithinAt) hgb
    ((convex_closedBall z₀ R).inter (convex_closedBall x ‖y - x‖)) hxS hyS
  simpa [g, B, pow_succ, mul_assoc] using he

end ArithCoh.Archimedean
