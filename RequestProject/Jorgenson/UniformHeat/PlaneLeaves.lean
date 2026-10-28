module

public import RequestProject.Jorgenson.UniformHeat.PlaneFamily
public import RequestProject.Archimedean.ChartHeatMetricBounds
public import RequestProject.Archimedean.ChartHeatMetricTaylor
public import RequestProject.Archimedean.ChartHeatPositiveMetricBounds

/-!
# Uniform leaf bounds for plane families

`u`-uniform versions of the compactness leaves of the chart heat-kernel analysis:
jet bounds (`exists_chartHeatMetricJetBounds`), first and second order Taylor remainders
(`exists_chartHeatFirstOrderTaylorBound`, `exists_chartHeatSecondOrderTaylorBound`).
The Taylor bounds are proved for general jointly smooth vector families `f : ℝ → ℂ → E`.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped ContDiff

namespace ArithCoh.Archimedean.UniformHeat

open ArithCoh.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint smoothness of a family of plane maps. -/
def JointSmooth (f : ℝ → ℂ → E) (Ω : Opens ℂ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => f p.1 p.2) (univ ×ˢ (Ω : Set ℂ))

namespace JointSmooth

variable {f : ℝ → ℂ → E} {Ω : Opens ℂ}

theorem slice (hf : JointSmooth f Ω) (u : ℝ) : ContDiffOn ℝ ∞ (f u) Ω := by
  intro z hz
  have h := hf.contDiffAt ((PlaneFamily.isOpen_dom Ω).mem_nhds (mk_mem_prod (mem_univ u) hz))
  exact (h.comp z (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℂ => (u, y)) z)).contDiffWithinAt

theorem fderiv (hf : JointSmooth f Ω) : JointSmooth (fun u => _root_.fderiv ℝ (f u)) Ω :=
  contDiffOn_pderiv (PlaneFamily.isOpen_dom Ω) hf

theorem exists_norm_bound (hf : JointSmooth f Ω) {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ‖f u x‖ ≤ M := by
  obtain ⟨B, hB⟩ := exists_bound_Icc_prod hf.continuousOn.norm hK
    (prod_mono (subset_univ _) hKΩ)
  exact ⟨max B 0, le_max_right _ _, fun u hu x hx => (hB u hu x hx).trans (le_max_left _ _)⟩

/-- Uniform first-order Taylor remainder on a closed disk. -/
theorem exists_firstOrderTaylorBound (hf : JointSmooth f Ω) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖f u y - f u x - _root_.fderiv ℝ (f u) x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hf.fderiv.fderiv.exists_norm_bound (isCompact_closedBall z₀ R) hKΩ
  refine ⟨C, hC, fun u hu => ?_⟩
  have hfu := hf.slice u
  have hd (z : ℂ) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (_root_.fderiv ℝ (f u)) z :=
    (hfu.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  have hLip : ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖_root_.fderiv ℝ (f u) y - _root_.fderiv ℝ (f u) x‖ ≤ C * ‖y - x‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z (hKΩ hz)).differentiableAt (by simp))
      (fun z hz => hbound u hu z hz)
      (convex_closedBall z₀ R) hx hy
  intro x hx y hy
  let S := closedBall z₀ R ∩ closedBall x ‖y - x‖
  have hxS : x ∈ S := ⟨hx, by simp [norm_nonneg]⟩
  have hyS : y ∈ S := ⟨hy, by simp [dist_eq_norm]⟩
  have hb : ∀ z ∈ S, ‖_root_.fderiv ℝ (f u) z - _root_.fderiv ℝ (f u) x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    exact (hLip x hx z hz.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz.2) hC)
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hfu.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz.1))).differentiableAt
      (by simp)) hb
    ((convex_closedBall z₀ R).inter (convex_closedBall x ‖y - x‖)) hxS hyS
  simpa only [pow_two, mul_assoc] using he

/-- Uniform second-order Taylor remainder on a closed disk. -/
theorem exists_secondOrderTaylorBound (hf : JointSmooth f Ω) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ‖f u y - f u x - _root_.fderiv ℝ (f u) x (y - x) -
        (1 / 2 : ℝ) • _root_.fderiv ℝ (_root_.fderiv ℝ (f u)) x (y - x) (y - x)‖ ≤
          C * ‖y - x‖ ^ 3 := by
  obtain ⟨C, hC, hb⟩ := hf.fderiv.exists_firstOrderTaylorBound hKΩ
  refine ⟨C, hC, fun u hu => ?_⟩
  have hfu := hf.slice u
  intro x hx y hy
  let B := _root_.fderiv ℝ (_root_.fderiv ℝ (f u)) x
  have hsym : ∀ v w, B v w = B w v :=
    (hfu.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx))).isSymmSndFDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using
        (show (2 : WithTop ℕ∞) ≤ ∞ by decide))
  let g : ℂ → E := fun z => f u z - f u x - _root_.fderiv ℝ (f u) x (z - x) -
    (1 / 2 : ℝ) • B (z - x) (z - x)
  let g' : ℂ → ℂ →L[ℝ] E := fun z =>
    _root_.fderiv ℝ (f u) z - _root_.fderiv ℝ (f u) x - B (z - x)
  have hg (z : ℂ) (hz : z ∈ closedBall z₀ R) : HasFDerivAt g (g' z) z := by
    have hl : HasFDerivAt (fun w => _root_.fderiv ℝ (f u) x (w - x))
        (_root_.fderiv ℝ (f u) x) z := by
      simpa only [ContinuousLinearMap.comp_id] using
        (_root_.fderiv ℝ (f u) x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (((hfu.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt
      (by simp)).hasFDerivAt.sub_const (f u x)).sub hl |>.sub
        (hasFDerivAt_chartHeatQuadraticJet B hsym x z)
  let S := closedBall z₀ R ∩ closedBall x ‖y - x‖
  have hxS : x ∈ S := ⟨hx, by simp [norm_nonneg]⟩
  have hyS : y ∈ S := ⟨hy, by simp [dist_eq_norm]⟩
  have hgb : ∀ z ∈ S, ‖g' z‖ ≤ C * ‖y - x‖ ^ 2 := by
    intro z hz
    apply (hb u hu x hx z hz.1).trans
    gcongr
    simpa [dist_eq_norm] using hz.2
  have he := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hg z hz.1).hasFDerivWithinAt) hgb
    ((convex_closedBall z₀ R).inter (convex_closedBall x ‖y - x‖)) hxS hyS
  simpa [g, B, pow_succ, mul_assoc] using he

end JointSmooth

namespace PlaneFamily

variable {Ω : Opens ℂ} (F : PlaneFamily Ω)

theorem jointSmooth : JointSmooth F.A Ω := F.joint

/-- Uniform version of `exists_chartHeatMetricJetBounds` (with a fixed line metric). -/
theorem exists_uniform_metricJetBounds {H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ M, 1 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall z₀ R,
      |F.A u x| ≤ M ∧ ‖fderiv ℝ (F.A u) x‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (F.A u)) x‖ ≤ M ∧
        ‖chartHeatLogMetricDerivative H x‖ ≤ M ∧
        ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M := by
  obtain ⟨M₁, hM₁, h₁⟩ := F.exists_uniform_jet_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M₂, hM₂, h₂⟩ := exists_chartHeatMetricJetBounds (F.smooth 0) hH hHpos hKΩ
  refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), fun u hu x hx => ?_⟩
  obtain ⟨a, b, c⟩ := h₁ u hu x hx
  obtain ⟨-, -, -, d, e⟩ := h₂ x hx
  exact ⟨a.trans (le_max_left _ _), b.trans (le_max_left _ _), c.trans (le_max_left _ _),
    d.trans (le_max_right _ _), e.trans (le_max_right _ _)⟩

/-- Uniform version of `exists_positive_chart_weight_bounds`. -/
theorem exists_uniform_weight_bounds {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a > 0, ∃ b, a ≤ b ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, a ≤ F.A u z ∧ F.A u z ≤ b :=
  F.exists_uniform_range hK hKΩ

/-- Restriction of a family to a smaller open set. -/
def restrict {Ω' : Opens ℂ} (h : (Ω' : Set ℂ) ⊆ Ω) : PlaneFamily Ω' where
  A := F.A
  joint := F.joint.mono (prod_mono subset_rfl h)
  pos u hu z hz := F.pos u hu z (h hz)

@[simp] theorem restrict_A {Ω' : Opens ℂ} (h : (Ω' : Set ℂ) ⊆ Ω) : (F.restrict h).A = F.A := rfl

end PlaneFamily

end ArithCoh.Archimedean.UniformHeat
