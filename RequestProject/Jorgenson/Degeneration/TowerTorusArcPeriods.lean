module

public import RequestProject.Jorgenson.Degeneration.TowerTorusArcGeom

/-!
# The periods of the translated crossing arc

For every differential `ω` of the exterior atlas `extAtlasQ M`,
`(arcChainQ M hb1).integral ω = (cChainQ M (1/2) …).integral ω` (`arcChainQ_integral`): pair 0's
argument translated by `i (h − 3/4)`:

* `g1` and the segment `S → C₂` lie in the disk `B(c₁ + sh, 7/160)`; `g3`, the tail `K → C₁′` and
  `C₁′ → E` in `B(c₃ + sh, 3/40)`; both disks lie in the target of the exterior chart `iQ`, where
  the coefficient of `ω` has a primitive (`PairZero.period_eq_of_ball`,
  `PairZero.period_add_eq_of_ball`);
* `hseg` is the reparametrized segment `C₂ → K` (`PairZero.period_comp_reparam`) and Codex's
  segment `C₂ → C₁′` splits at `K` (`PairZero.period_seg_split`).

Hence `arcDatumQ M hb1 : ArcDatum (seedFayQ M)`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.TowerTorusBase ArithCoh.Jorgenson.Degeneration.TowerFay2

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusArc

open ArithCoh.Jorgenson.Degeneration.PairZero (arcCurve g1 hseg g3 x1 y1 x2 y2 x3 y3 x1' y1'
  x2' x3' y3' mkC c₁ c₃)

variable {b : ℝ} {hb : 0 < b} {d : ℕ} (M : PairSpec b hb d) (hb1 : 1 ≤ b)
include hb1

/-! ### The two disks -/

omit hb1 in
theorem mem_ball_sh {W c : ℂ} {R : ℝ} (h : W - sh M ∈ Metric.ball c R) :
    W ∈ Metric.ball (c + sh M) R := by
  rw [Metric.mem_ball, dist_eq_norm] at h ⊢
  rwa [show W - (c + sh M) = W - sh M - c by ring]

omit hb1 in
theorem sub_mem_ball_sh {W c : ℂ} {R : ℝ} (h : W ∈ Metric.ball (c + sh M) R) :
    W - sh M ∈ Metric.ball c R := by
  rw [Metric.mem_ball, dist_eq_norm] at h ⊢
  rwa [show W - sh M - c = W - (c + sh M) by ring]

theorem ball₁_sub :
    Metric.ball (c₁ + sh M) (7 / 160) ⊆ ((extAtlasQ M).chart (iQ M)).target := by
  intro W hW
  have hW0 := sub_mem_ball_sh M hW
  obtain ⟨hr, hi⟩ := PairZero.re_im_of_ball hW0
  simp only [c₁, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hr hi
  rw [abs_lt] at hr hi
  have hfar : 1 / 64 < ‖W - sh M - pt₂ 1‖ := PairZero.far_of_ball hW0 (by
    refine PairZero.le_norm_of_sq ?_ ?_
    · norm_num
    · rw [PairZero.pt₂_one]; simp [c₁]; norm_num)
  have := mem_extTarget M hb1 (W := W - sh M) (by linarith) (by linarith) (by linarith)
    (by linarith) (PairZero.lt_norm_of_re ?_) hfar
  · simpa using this
  · rw [PairZero.sub_pt₁_re, abs_of_pos (by linarith)]; linarith

theorem ball₃_sub :
    Metric.ball (c₃ + sh M) (3 / 40) ⊆ ((extAtlasQ M).chart (iQ M)).target := by
  intro W hW
  have hW0 := sub_mem_ball_sh M hW
  obtain ⟨hr, hi⟩ := PairZero.re_im_of_ball hW0
  simp only [c₃, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hr hi
  rw [abs_lt] at hr hi
  have hfar : 1 / 64 < ‖W - sh M - pt₁ 1‖ := PairZero.far_of_ball hW0 (by
    refine PairZero.le_norm_of_sq ?_ ?_
    · norm_num
    · rw [PairZero.pt₁_one]; simp [c₃]; norm_num)
  have := mem_extTarget M hb1 (W := W - sh M) (by norm_num at hr ⊢; linarith) (by linarith)
    (by linarith) (by linarith) hfar (PairZero.lt_norm_of_re ?_)
  · simpa using this
  · rw [PairZero.sub_pt₂_re, abs_of_neg (by linarith)]; linarith

/-! ### Codex's crossing segments, numerically -/

theorem cWQ0_eq : cWQ M (1 / 2) 0 = ((33 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I + sh M := by
  simp only [cWQ, Matrix.cons_val_zero, ← pt₂_add_sh M, PairZero.pt₂_one, eps_of_one_le hb1]
  push_cast; ring
theorem cWQ1_eq : cWQ M (1 / 2) 1 = ((33 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I + sh M := by
  simp only [cWQ, Matrix.cons_val_one, Matrix.cons_val_zero, ← pt₂_add_sh M, PairZero.pt₂_one,
    eps_of_one_le hb1]
  push_cast; ring
theorem cWQ2_eq : cWQ M (1 / 2) 2 = ((17 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I + sh M := by
  simp only [cWQ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← pt₁_add_sh M,
    PairZero.pt₁_one, eps_of_one_le hb1]
  push_cast; ring
theorem cDQ0_eq : cDQ b 0 = ((1 / 16 : ℝ) : ℂ) * I := by
  simp only [cDQ, Matrix.cons_val_zero, eps_of_one_le hb1]
theorem cDQ1_eq : cDQ b 1 = ((-1 / 2 : ℝ) : ℂ) := by
  simp only [cDQ, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
theorem cDQ2_eq : cDQ b 2 = -(((1 / 16 : ℝ) : ℂ) * I) := by
  simp only [cDQ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, eps_of_one_le hb1]

omit hb1 in
theorem cIdxQ_eq (k : Fin 3) : (Sum.inl (Sum.inl (cIdxQ M k)) : IdxR d) = iQ M := by
  fin_cases k <;> rfl

theorem cChainQ_curve (k : Fin 3) :
    (cChainQ M (1 / 2) PairZero.hr_half PairZero.hr1_half).curve k =
      seg (cWQ M (1 / 2) k) (cDQ b k) := rfl

theorem seg_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    seg (cWQ M (1 / 2) k) (cDQ b k) t ∈ ((extAtlasQ M).chart (iQ M)).target := by
  have := (cChainQ M (1 / 2) PairZero.hr_half PairZero.hr1_half).mem k
    (by rwa [uIcc_of_le zero_le_one])
  rw [cChainQ_curve M hb1] at this
  change _ ∈ ((extAtlasQ M).chart (Sum.inl (Sum.inl (cIdxQ M k)))).target at this
  rwa [cIdxQ_eq] at this

omit hb1 in
theorem seg_scale (W D : ℂ) (l t : ℝ) : seg W ((l : ℂ) * D) t = seg W D (l * t) := by
  simp only [seg]; push_cast; ring

/-! ### The exterior periods -/

variable (ω : Differential (extAtlasQ M) ℂ)

theorem period_g1 : period ω (iQ M) (arcQ M 0) = period ω (iQ M) (seg (cWQ M (1 / 2) 0) (cDQ b 0)) := by
  apply PairZero.period_eq_of_ball ω (iQ M) (ball₁_sub M hb1) _ _ (arcQ_contDiff M 0)
    (seg_contDiff _ _)
  · intro t ht
    have := PairZero.x1_bounds ht; have := PairZero.y1_bounds ht
    apply mem_ball_sh
    simp only [arcQ, add_sub_cancel_right]
    exact PairZero.mem_ball₁ (by simp [arcCurve, g1]; linarith) (by simp [arcCurve, g1]; linarith)
      (by simp [arcCurve, g1]; linarith) (by simp [arcCurve, g1]; linarith)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball_sh
    apply PairZero.mem_ball₁ <;> rw [cWQ0_eq M hb1, cDQ0_eq hb1] <;> simp [seg] <;> nlinarith
  · rw [arcQ_zero_zero M hb1, cWQ0_eq M hb1, ← pt₂_add_sh M, PairZero.pt₂_one]; simp [seg]
    push_cast; ring
  · simp only [arcQ, show arcCurve 0 1 = g1 1 from rfl]
    rw [PairZero.g1_one, cWQ0_eq M hb1, cDQ0_eq hb1]; simp [seg]; push_cast; ring

theorem period_hseg : period ω (iQ M) (arcQ M 1) =
    period ω (iQ M) (seg (cWQ M (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cDQ b 1)) := by
  have hlin : arcQ M 1 = seg (cWQ M (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cDQ b 1) ∘
      (fun t => t / 2 + 3 / 2 * t ^ 2 - t ^ 3) := by
    funext t
    rw [cWQ1_eq M hb1, cDQ1_eq hb1]
    simp only [arcQ, show arcCurve 1 t = hseg t from rfl, hseg, mkC, x2, y2, seg,
      Function.comp]
    push_cast
    ring
  rw [hlin]
  apply PairZero.period_comp_reparam ω (iQ M) _ (seg_contDiff _ _)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    rw [seg_scale]
    exact seg_mem M hb1 1 ⟨by nlinarith, by nlinarith⟩
  · intro t
    have h2 := hasDerivAt_pow 2 t
    have h3 := hasDerivAt_pow 3 t
    have h := (((hasDerivAt_id t).div_const 2).add (h2.const_mul (3 / 2 : ℝ))).sub h3
    convert h using 1
  · fun_prop
  · simp
  · norm_num
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hA : 0 ≤ (1 - t) * (1 + t / 2 - t ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    constructor <;> nlinarith [mul_nonneg h0 h0]

theorem period_g3 :
    period ω (iQ M) (seg (cWQ M (1 / 2) 1 + ((3 / 4 : ℝ) : ℂ) * cDQ b 1)
        (((1 - 3 / 4 : ℝ) : ℂ) * cDQ b 1)) +
      period ω (iQ M) (seg (cWQ M (1 / 2) 2) (cDQ b 2)) = period ω (iQ M) (arcQ M 2) := by
  apply PairZero.period_add_eq_of_ball ω (iQ M) (ball₃_sub M hb1) _ _ (arcQ M 2)
    (seg_contDiff _ _) (seg_contDiff _ _) (arcQ_contDiff M 2)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball_sh
    apply PairZero.mem_ball₃ <;> rw [cWQ1_eq M hb1, cDQ1_eq hb1] <;> simp [seg] <;> nlinarith
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball_sh
    apply PairZero.mem_ball₃ <;> rw [cWQ2_eq M hb1, cDQ2_eq hb1] <;> simp [seg] <;> nlinarith
  · intro t ht
    have := PairZero.x3_bounds ht; have := PairZero.y3_bounds ht
    apply mem_ball_sh
    simp only [arcQ, add_sub_cancel_right]
    exact PairZero.mem_ball₃ (by simp [arcCurve, g3]; linarith) (by simp [arcCurve, g3]; linarith)
      (by simp [arcCurve, g3]; linarith) (by simp [arcCurve, g3]; linarith)
  · simp only [arcQ, show arcCurve 2 0 = g3 0 from rfl]
    rw [PairZero.g3_zero, cWQ1_eq M hb1, cDQ1_eq hb1]; simp [seg]; push_cast; ring
  · rw [cWQ1_eq M hb1, cDQ1_eq hb1, cWQ2_eq M hb1]; simp [seg]; push_cast; ring
  · rw [arcQ_two_one M hb1, cWQ2_eq M hb1, cDQ2_eq hb1, ← pt₁_add_sh M, PairZero.pt₁_one]
    simp [seg]; push_cast; ring

theorem period_seg1 :
    period ω (iQ M) (seg (cWQ M (1 / 2) 1) (cDQ b 1)) =
      period ω (iQ M) (seg (cWQ M (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cDQ b 1)) +
        period ω (iQ M) (seg (cWQ M (1 / 2) 1 + ((3 / 4 : ℝ) : ℂ) * cDQ b 1)
          (((1 - 3 / 4 : ℝ) : ℂ) * cDQ b 1)) :=
  PairZero.period_seg_split ω (iQ M) _ _ (3 / 4) (by norm_num) (by norm_num)
    (fun t ht => seg_mem M hb1 1 ht)

/-- **The translated arc has Codex's crossing periods, for every exterior differential.** -/
theorem arcChainQ_integral :
    (arcChainQ M hb1).integral ω =
      (cChainQ M (1 / 2) PairZero.hr_half PairZero.hr1_half).integral ω := by
  unfold ChartChain.integral
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change period ω (iQ M) (arcQ M 0) + period ω (iQ M) (arcQ M 1) + period ω (iQ M) (arcQ M 2) =
    period ω (Sum.inl (Sum.inl (cIdxQ M 0))) (seg (cWQ M (1 / 2) 0) (cDQ b 0)) +
      period ω (Sum.inl (Sum.inl (cIdxQ M 1))) (seg (cWQ M (1 / 2) 1) (cDQ b 1)) +
      period ω (Sum.inl (Sum.inl (cIdxQ M 2))) (seg (cWQ M (1 / 2) 2) (cDQ b 2))
  rw [cIdxQ_eq, cIdxQ_eq, cIdxQ_eq, period_g1 M hb1, period_hseg M hb1, ← period_g3 M hb1,
    period_seg1 M hb1]
  ring

omit hb1 in
theorem seedFayQ_r : (seedFayQ M).r = 1 / 2 := rfl

/-- **The arc datum of the marked pair `M`** for the seed data `seedFayQ M`. -/
def arcDatumQ : ArcDatum (seedFayQ M) where
  toArcGeom := arcGeomQ M hb1
  periods ω := arcChainQ_integral M hb1 ω

end ArithCoh.Jorgenson.Degeneration.TowerTorusArc
