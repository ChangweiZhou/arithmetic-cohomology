module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Torus
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Spin

/-!
# The C¹ crossing arc of every marked pair of the extended torus atlas

For a marked pair `M : PairSpec b hb d` (`1 ≤ b`, so `ε = eps b = 1/16`) of `torusAtlasR b hb d`
the crossing chain `cChainQ M (1/2)` is pair 0's `cChain` translated by `i (h − 3/4)`. We
translate pair 0's three C¹ polynomial pieces `g1 · hseg · g3` (`PairZero.arcCurve`) by the
same vector (`arcQ M`), in the flat chart `(true, M.c)` of the exterior atlas:

* `mem_target_box`: the translated pair-0 working box lies in the chart target and in the
  exterior of `M`;
* `arcChainQ M : ChartChain (extAtlasQ M) 2`;
* `arcGeomQ M hb1 : ArcGeom (torusAtlasR b hb d) M.B (1/2) …`: start/finish at the cut points,
  regularity, C¹ joins, injectivity (`PairZero.arc_inj` and a lattice argument), radial
  directions (`+3` at the start in the second marked coordinate, `−3` at the end in the first),
  avoidance of the radial cut segments.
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
  x2' x3' y3' mkC)

variable {b : ℝ} {hb : 0 < b} {d : ℕ} (M : PairSpec b hb d)

/-! ### Numerics -/

theorem eps_of_one_le (hb1 : 1 ≤ b) : eps b = 1 / 16 := by
  unfold eps; rw [min_eq_left hb1]

/-- The translation `i (h − 3/4)` taking pair 0's marked points to those of `M`. -/
def sh : ℂ := ((M.h - 3 / 4 : ℝ) : ℂ) * I

@[simp] theorem sh_re : (sh M).re = 0 := by simp [sh]
@[simp] theorem sh_im : (sh M).im = M.h - 3 / 4 := by simp [sh]

theorem pt₁_add_sh : pt₁ 1 + sh M = M.p₁ := by
  apply Complex.ext <;> simp [PairZero.pt₁_one]

theorem pt₂_add_sh : pt₂ 1 + sh M = M.p₂ := by
  apply Complex.ext <;> simp [PairZero.pt₂_one]

theorem sub_p₁ (W : ℂ) : W + sh M - M.p₁ = W - pt₁ 1 := by
  rw [← pt₁_add_sh M]; ring

theorem sub_p₂ (W : ℂ) : W + sh M - M.p₂ = W - pt₂ 1 := by
  rw [← pt₂_add_sh M]; ring

/-- A lattice vector with small coordinates vanishes. -/
theorem lat_small {l : ℂ} (hl : l ∈ (lat b hb).lattice) (h1 : |l.re| < 1) (h2 : |l.im| < b) :
    l = 0 := by
  obtain ⟨m, n, hm, hn⟩ := lat_re_im b hb hl
  rw [hm, abs_lt] at h1
  rw [hn, abs_lt] at h2
  have hm0 : m = 0 := by
    have a : (-1 : ℝ) < m := h1.1
    have c : (m : ℝ) < 1 := h1.2
    have : -1 < m := by exact_mod_cast a
    have : m < 1 := by exact_mod_cast c
    omega
  have hn0 : n = 0 := by
    have a : (-1 : ℝ) < n := by
      by_contra hc; push_neg at hc; nlinarith [h2.1]
    have c : (n : ℝ) < 1 := by
      by_contra hc; push_neg at hc; nlinarith [h2.2]
    have : -1 < n := by exact_mod_cast a
    have : n < 1 := by exact_mod_cast c
    omega
  apply Complex.ext
  · rw [hm, hm0]; simp
  · rw [hn, hn0]; simp

/-- Two points with nearby coordinates and the same image in the torus are equal. -/
theorem eq_of_proj_eq {W W' : ℂ} (h : proj b hb W = proj b hb W') (h1 : |W.re - W'.re| < 1)
    (h2 : |W.im - W'.im| < b) : W = W' := by
  have hl := (proj_eq_proj_iff b hb).mp h
  have := lat_small hl (by rw [sub_re, abs_sub_comm]; exact h1)
    (by rw [sub_im, abs_sub_comm]; exact h2)
  exact (sub_eq_zero.mp this).symm

/-- Far from `p`, modulo the lattice (`1 ≤ b`). -/
theorem far_all (hb1 : 1 ≤ b) {W p : ℂ} (hfar : 1 / 64 < ‖W - p‖) (hre : |(W - p).re| ≤ 5 / 8)
    (him : |(W - p).im| ≤ 1 / 4) (l : ℂ) (hl : l ∈ (lat b hb).lattice) :
    eps b / 4 < ‖W - p - l‖ := by
  rw [eps_of_one_le hb1]
  by_cases h0 : l = 0
  · subst h0; norm_num; simpa using hfar
  · have h1 : 1 ≤ ‖l‖ := by
      have := norm_ge_of_mem_lat b hb hl h0
      rwa [min_eq_left hb1] at this
    have hn : ‖W - p‖ ≤ 7 / 8 := by
      calc ‖W - p‖ ≤ |(W - p).re| + |(W - p).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 7 / 8 := by linarith
    have : ‖l‖ ≤ ‖W - p - l‖ + ‖W - p‖ := by
      calc ‖l‖ = ‖(W - p) - (W - p - l)‖ := by congr 1; ring
        _ ≤ ‖W - p‖ + ‖W - p - l‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith

/-! ### The working box -/

/-- The flat chart of the arcs. -/
abbrev iQ : IdxR d := .inl (.inl (true, M.c))

theorem chartR_iQ : chartR b hb d (iQ M) = torusChart 0 b hb (true, M.c) := rfl

/-- **The translated pair-0 working box lies in the exterior of `M`.** -/
theorem mem_ext_box (hb1 : 1 ≤ b) {W : ℂ} (hr1 : 33 / 64 ≤ W.re) (hr2 : W.re ≤ 9 / 8)
    (hi1 : 11 / 16 ≤ W.im) (hi2 : W.im < 7 / 8) (h₁ : 1 / 64 < ‖W - pt₁ 1‖)
    (h₂ : 1 / 64 < ‖W - pt₂ 1‖) : proj b hb (W + sh M) ∈ extQ M := by
  apply mem_extQ_of_far M
  · intro l hl
    rw [sub_p₁]
    refine far_all hb1 h₁ ?_ ?_ l hl
    · rw [PairZero.sub_pt₁_re, abs_le]; constructor <;> linarith
    · rw [PairZero.sub_pt₁_im, abs_le]; constructor <;> linarith
  · intro l hl
    rw [sub_p₂]
    refine far_all hb1 h₂ ?_ ?_ l hl
    · rw [PairZero.sub_pt₂_re, abs_le]; constructor <;> linarith
    · rw [PairZero.sub_pt₂_im, abs_le]; constructor <;> linarith

theorem mem_torusTarget_box {W : ℂ} (hr1 : 33 / 64 ≤ W.re) (hr2 : W.re ≤ 9 / 8)
    (hi1 : 11 / 16 ≤ W.im) (hi2 : W.im < 7 / 8) (hb1 : 1 ≤ b) :
    W + sh M ∈ (torusChart 0 b hb (true, M.c)).target := by
  have hc1 := M.clo
  have hc2 := M.chi
  rw [eps_of_one_le hb1] at hc1 hc2
  rw [mem_torusChart_target' b hb]
  simp only [add_re, add_im, sh_re, sh_im, show offset true = 1 / 2 from rfl]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The translated working box lies in the target of the exterior chart `iQ`.** -/
theorem mem_extTarget (hb1 : 1 ≤ b) {W : ℂ} (hr1 : 33 / 64 ≤ W.re) (hr2 : W.re ≤ 9 / 8)
    (hi1 : 11 / 16 ≤ W.im) (hi2 : W.im < 7 / 8) (h₁ : 1 / 64 < ‖W - pt₁ 1‖)
    (h₂ : 1 / 64 < ‖W - pt₂ 1‖) :
    W + sh M ∈ ((extAtlasQ M).chart (iQ M)).target :=
  openAtlasQ_mem_target M (i := iQ M) (mem_torusTarget_box M hr1 hr2 hi1 hi2 hb1)
    (by simpa using mem_ext_box M hb1 hr1 hr2 hi1 hi2 h₁ h₂)

theorem extAtlasQ_symm_iQ {W : ℂ} (hW : W ∈ ((extAtlasQ M).chart (iQ M)).target) :
    (((extAtlasQ M).chart (iQ M)).symm W : FlatTorus) = proj b hb W := by
  rw [extAtlasQ_symm_val M _ hW]; simp


/-! ### The planar pieces in the working box -/

/-- Pair 0's arc points lie in the working box, away from the marked points. -/
theorem arcCurve_box (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    33 / 64 ≤ (arcCurve k t).re ∧ (arcCurve k t).re ≤ 9 / 8 ∧ 11 / 16 ≤ (arcCurve k t).im ∧
      (arcCurve k t).im < 7 / 8 ∧ 1 / 64 < ‖arcCurve k t - pt₁ 1‖ ∧
      1 / 64 < ‖arcCurve k t - pt₂ 1‖ := by
  fin_cases k
  · obtain ⟨hx1, hx2⟩ := PairZero.x1_bounds ht
    obtain ⟨hy1, hy2⟩ := PairZero.y1_bounds ht
    simp only [arcCurve, Fin.zero_eta, Matrix.cons_val_zero, g1, PairZero.mkC_re,
      PairZero.mkC_im]
    refine ⟨by linarith, by linarith, by linarith, by linarith, PairZero.lt_norm_of_re ?_,
      PairZero.lt_norm_of_re ?_⟩
    · rw [PairZero.sub_pt₁_re, PairZero.mkC_re, abs_of_pos (by linarith)]; linarith
    · rw [PairZero.sub_pt₂_re, PairZero.mkC_re, abs_of_pos (by linarith)]; linarith
  · obtain ⟨hx1, hx2⟩ := PairZero.x2_bounds ht
    simp only [arcCurve, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hseg,
      PairZero.mkC_re, PairZero.mkC_im, y2]
    refine ⟨by linarith, by linarith, by norm_num, by norm_num, PairZero.lt_norm_of_im ?_,
      PairZero.lt_norm_of_im ?_⟩
    · rw [PairZero.sub_pt₁_im, PairZero.mkC_im]; simp [y2]; norm_num [abs_of_pos]
    · rw [PairZero.sub_pt₂_im, PairZero.mkC_im]; simp [y2]; norm_num [abs_of_pos]
  · obtain ⟨hx1, hx2⟩ := PairZero.x3_bounds ht
    obtain ⟨hy1, hy2⟩ := PairZero.y3_bounds ht
    simp only [arcCurve, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, g3, PairZero.mkC_re, PairZero.mkC_im]
    refine ⟨by linarith, by linarith, by linarith, by linarith, PairZero.lt_norm_of_re ?_,
      PairZero.lt_norm_of_re ?_⟩
    · rw [PairZero.sub_pt₁_re, PairZero.mkC_re, abs_of_pos (by linarith)]; linarith
    · rw [PairZero.sub_pt₂_re, PairZero.mkC_re, abs_of_neg (by linarith)]; linarith

/-- **The translated arc pieces.** -/
def arcQ (k : Fin 3) (t : ℝ) : ℂ := arcCurve k t + sh M

theorem arcQ_mem (hb1 : 1 ≤ b) (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcQ M k t ∈ ((extAtlasQ M).chart (iQ M)).target := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := arcCurve_box k ht
  exact mem_extTarget M hb1 h1 h2 h3 h4 h5 h6

theorem arcCurve_contDiff (k : Fin 3) : ContDiff ℝ 1 (arcCurve k) := by
  fin_cases k
  · exact PairZero.g1_contDiff
  · exact PairZero.hseg_contDiff
  · exact PairZero.g3_contDiff

theorem arcQ_contDiff (k : Fin 3) : ContDiff ℝ 1 (arcQ M k) :=
  (arcCurve_contDiff k).add contDiff_const

theorem arcQ_deriv (k : Fin 3) (t : ℝ) : deriv (arcQ M k) t = deriv (arcCurve k) t := by
  unfold arcQ
  exact deriv_add_const _

theorem arcQ_eq_iff {k l : Fin 3} {s t : ℝ} : arcQ M k s = arcQ M l t ↔
    arcCurve k s = arcCurve l t := by
  unfold arcQ; exact add_left_inj _

/-- **The translated smooth crossing chain** in the flat chart `(true, M.c)`. -/
def arcChainQ (hb1 : 1 ≤ b) : ChartChain (extAtlasQ M) 2 where
  index _ := iQ M
  curve := arcQ M
  smooth := arcQ_contDiff M
  mem k t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    exact arcQ_mem M hb1 k ht
  join k := by
    fin_cases k
    · change ((extAtlasQ M).chart (iQ M)).symm (arcQ M 0 1) =
        ((extAtlasQ M).chart (iQ M)).symm (arcQ M 1 0)
      congr 1
      exact (arcQ_eq_iff M).mpr PairZero.g1_one_eq_hseg_zero
    · change ((extAtlasQ M).chart (iQ M)).symm (arcQ M 1 1) =
        ((extAtlasQ M).chart (iQ M)).symm (arcQ M 2 0)
      congr 1
      exact (arcQ_eq_iff M).mpr PairZero.hseg_one_eq_g3_zero

variable (hb1 : 1 ≤ b)
include hb1

theorem arcChainQ_index (k : Fin 3) : (arcChainQ M hb1).index k = iQ M := rfl
theorem arcChainQ_curve : (arcChainQ M hb1).curve = arcQ M := rfl

theorem arcQ_zero_zero : arcQ M 0 0 = M.p₂ + ((1 / 32 : ℝ) : ℂ) := by
  rw [arcQ, show arcCurve 0 0 = g1 0 from rfl, PairZero.g1_zero, ← pt₂_add_sh, PairZero.pt₂_one]
  push_cast; ring

theorem arcQ_two_one : arcQ M 2 1 = M.p₁ + ((1 / 32 : ℝ) : ℂ) := by
  rw [arcQ, show arcCurve 2 1 = g3 1 from rfl, PairZero.g3_one, ← pt₁_add_sh, PairZero.pt₁_one]
  push_cast; ring

theorem chartPt_val (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((extAtlasQ M).chart (iQ M)).symm (arcQ M k t) : FlatTorus) = proj b hb (arcQ M k t) :=
  extAtlasQ_symm_iQ M (arcQ_mem M hb1 k ht)

theorem arcChainQ_start : (arcChainQ M hb1).start = secondCutPoint M.B (1 / 2)
    PairZero.hr_half PairZero.hr1_half := by
  apply Subtype.ext
  change (((extAtlasQ M).chart (iQ M)).symm (arcQ M 0 0) : FlatTorus) = M.B.second.symm _
  rw [chartPt_val M hb1 0 (by simp), M.second_symm, arcQ_zero_zero M hb1, eps_of_one_le hb1]
  congr 1; push_cast; ring

theorem arcChainQ_finish : (arcChainQ M hb1).finish = firstCutPoint M.B (1 / 2)
    PairZero.hr_half PairZero.hr1_half := by
  apply Subtype.ext
  change (((extAtlasQ M).chart (iQ M)).symm (arcQ M 2 1) : FlatTorus) = M.B.first.symm _
  rw [chartPt_val M hb1 2 (by simp), M.first_symm, arcQ_two_one M hb1, eps_of_one_le hb1]
  congr 1; push_cast; ring


/-! ### Regularity and C¹ joins -/

omit hb1 in
theorem arcCurve_deriv_ne (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (arcCurve k) t ≠ 0 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k
  · change deriv g1 t ≠ 0
    rw [PairZero.g1_deriv]
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [x1', y1'] at hr hi
    rcases hi with hi | hi <;> [skip; skip] <;> nlinarith
  · change deriv hseg t ≠ 0
    rw [PairZero.hseg_deriv]
    have : x2' t < 0 := by unfold x2'; nlinarith
    exact_mod_cast this.ne
  · change deriv g3 t ≠ 0
    rw [PairZero.g3_deriv]
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hr
    have : x3' t < 0 := by unfold x3'; nlinarith [sq_nonneg (t - 1 / 2)]
    linarith

theorem arcChainQ_regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1, deriv ((arcChainQ M hb1).curve k) t ≠ 0 := by
  intro k t ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [arcChainQ_curve, arcQ_deriv]
  exact arcCurve_deriv_ne k ht

theorem arcChainQ_join : ∀ k : Fin 2,
    deriv (transition (extAtlasQ M).chart ((arcChainQ M hb1).index k.castSucc)
        ((arcChainQ M hb1).index k.succ)) ((arcChainQ M hb1).curve k.castSucc 1) *
      deriv ((arcChainQ M hb1).curve k.castSucc) 1 = deriv ((arcChainQ M hb1).curve k.succ) 0 := by
  intro k
  simp only [arcChainQ_index, arcChainQ_curve]
  rw [transition_deriv_self _ _ (arcQ_mem M hb1 _ (by simp)), one_mul, arcQ_deriv, arcQ_deriv]
  fin_cases k
  · change deriv g1 1 = deriv hseg 0
    rw [PairZero.g1_deriv, PairZero.hseg_deriv]
    apply Complex.ext <;> simp [x1', y1', x2'] <;> norm_num
  · change deriv hseg 1 = deriv g3 0
    rw [PairZero.hseg_deriv, PairZero.g3_deriv]
    apply Complex.ext <;> simp [x2', x3', y3'] <;> norm_num

/-! ### Injectivity -/

theorem chartPt_eq {k l : Fin 3} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : proj b hb (arcQ M k s) = proj b hb (arcQ M l t)) : arcCurve k s = arcCurve l t := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := arcCurve_box k hs
  obtain ⟨c1, c2, c3, c4, -, -⟩ := arcCurve_box l ht
  refine (arcQ_eq_iff M).mp (eq_of_proj_eq h ?_ ?_)
  · simp only [arcQ, add_re, sh_re, add_zero]; rw [abs_lt]; constructor <;> linarith
  · simp only [arcQ, add_im, sh_im]; rw [abs_lt]; constructor <;> linarith

theorem arcChainQ_injective : ∀ (k l : Fin (2 + 1)) (s t : ℝ), s ∈ Ico (0 : ℝ) 1 →
    t ∈ Ico (0 : ℝ) 1 →
    ((extAtlasQ M).chart ((arcChainQ M hb1).index k)).symm ((arcChainQ M hb1).curve k s) =
      ((extAtlasQ M).chart ((arcChainQ M hb1).index l)).symm ((arcChainQ M hb1).curve l t) →
    k = l ∧ s = t := by
  intro k l s t hs ht h
  have h' := congrArg Subtype.val h
  simp only [arcChainQ_index, arcChainQ_curve] at h'
  rw [chartPt_val M hb1 k (Ico_subset_Icc_self hs), chartPt_val M hb1 l (Ico_subset_Icc_self ht)] at h'
  exact PairZero.arc_inj k l hs ht
    (chartPt_eq M hb1 (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) h')

omit hb1 in
/-- The arc meets the height `3/4` only at its two endpoints. -/
theorem arcCurve_im_eq (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (arcCurve k t).im = 3 / 4) : (k = 0 ∧ t = 0) ∨ (k = 2 ∧ t = 1) := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k
  · left
    simp only [arcCurve, Fin.zero_eta, Matrix.cons_val_zero, g1, PairZero.mkC_im, y1] at h
    refine ⟨rfl, ?_⟩
    have : t ^ 2 * (3 - 2 * t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
    · linarith
  · exfalso
    simp only [arcCurve, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hseg,
      PairZero.mkC_im, y2] at h
    norm_num at h
  · right
    simp only [arcCurve, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, g3, PairZero.mkC_im, y3] at h
    refine ⟨rfl, ?_⟩
    have : (1 - t) ^ 2 * (1 + 2 * t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h'; linarith
    · linarith

omit hb1 in
theorem arcCurve_zero_zero_re : (arcCurve 0 0).re = 33 / 32 := by
  simp [arcCurve, g1, x1]

omit hb1 in
theorem arcCurve_two_one_re : (arcCurve 2 1).re = 17 / 32 := by
  change (g3 1).re = _
  rw [PairZero.g3_one]; simp

theorem arcChainQ_finish_ne : ∀ (k : Fin (2 + 1)) (s : ℝ), s ∈ Ico (0 : ℝ) 1 →
    ((extAtlasQ M).chart ((arcChainQ M hb1).index k)).symm ((arcChainQ M hb1).curve k s) ≠
      (arcChainQ M hb1).finish := by
  intro k s hs h
  have h' := congrArg Subtype.val h
  change (((extAtlasQ M).chart (iQ M)).symm (arcQ M k s) : FlatTorus) =
    (((extAtlasQ M).chart (iQ M)).symm (arcQ M 2 1) : FlatTorus) at h'
  rw [chartPt_val M hb1 k (Ico_subset_Icc_self hs), chartPt_val M hb1 2 (by simp)] at h'
  have he := chartPt_eq M hb1 (Ico_subset_Icc_self hs) (by simp) h'
  have him : (arcCurve k s).im = 3 / 4 := by
    rw [he]; change (g3 1).im = _; rw [PairZero.g3_one]; simp
  rcases arcCurve_im_eq k (Ico_subset_Icc_self hs) him with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := congrArg Complex.re he
    rw [arcCurve_zero_zero_re, arcCurve_two_one_re] at this; norm_num at this
  · exact absurd hs.2 (lt_irrefl _)

/-! ### Radial directions -/

omit hb1 in
theorem second_proj {W : ℂ} (hW : ‖W - M.p₂‖ ≤ eps b) :
    M.B.second (proj b hb W) = (W - M.p₂) / eps b := by
  have hep := eps_pos b hb
  set u : ℂ := (W - M.p₂) / eps b with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep, div_le_one hep]
    exact hW
  have ht : u ∈ M.B.second.target := M.B.second_disk (by simpa using hun)
  have hs : M.B.second.symm u = proj b hb W := by
    have hne := eps_ne_zero b hb
    rw [M.second_symm, hu]; congr 1; field_simp; ring
  rw [← hs, M.B.second.right_inv ht]

omit hb1 in
theorem first_proj {W : ℂ} (hW : ‖W - M.p₁‖ ≤ eps b) :
    M.B.first (proj b hb W) = (W - M.p₁) / eps b := by
  have hep := eps_pos b hb
  set u : ℂ := (W - M.p₁) / eps b with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep, div_le_one hep]
    exact hW
  have ht : u ∈ M.B.first.target := M.B.first_disk (by simpa using hun)
  have hs : M.B.first.symm u = proj b hb W := by
    have hne := eps_ne_zero b hb
    rw [M.first_symm, hu]; congr 1; field_simp; ring
  rw [← hs, M.B.first.right_inv ht]

theorem arcChainQ_start_dir : ∃ v : ℝ, 0 < v ∧ HasDerivWithinAt
    (fun t => M.B.second ((((extAtlasQ M).chart ((arcChainQ M hb1).index 0)).symm
      ((arcChainQ M hb1).curve 0 t) : M.B.exterior) : FlatTorus)) (v : ℂ) (Ici 0) 0 := by
  refine ⟨3, by norm_num, ?_⟩
  have he := eps_of_one_le hb1
  have hd : HasDerivAt (fun t => (arcQ M 0 t - M.p₂) / eps b) (3 : ℂ) 0 := by
    have h := ((((PairZero.g1_hasDerivAt 0).add_const (sh M)).sub_const M.p₂).div_const
      ((eps b : ℝ) : ℂ))
    convert h using 1
    rw [he]; simp [x1', y1']; try norm_num
  have hc : ContinuousAt (fun t => ‖arcQ M 0 t - M.p₂‖) 0 :=
    (((arcQ_contDiff M 0).continuous.sub continuous_const).norm).continuousAt
  have h0 : ‖arcQ M 0 0 - M.p₂‖ < eps b := by
    rw [arcQ_zero_zero M hb1, he]; simp; norm_num [abs_of_pos]
  have hev : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), (fun t => M.B.second ((((extAtlasQ M).chart
      ((arcChainQ M hb1).index 0)).symm ((arcChainQ M hb1).curve 0 t) : M.B.exterior) :
        FlatTorus)) t = (arcQ M 0 t - M.p₂) / eps b := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖arcQ M 0 t - M.p₂‖ < eps b :=
      hc.eventually_lt continuousAt_const h0
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := eventually_lt_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
      with t h1 h2 h3
    simp only [arcChainQ_index, arcChainQ_curve]
    rw [chartPt_val M hb1 0 ⟨h3, h2.le⟩, second_proj M h1.le]
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq hev ?_
  simp only [arcChainQ_index, arcChainQ_curve]
  rw [chartPt_val M hb1 0 (by simp), second_proj M h0.le]

theorem arcChainQ_finish_dir : ∃ v : ℝ, 0 < v ∧ HasDerivWithinAt
    (fun t => M.B.first ((((extAtlasQ M).chart ((arcChainQ M hb1).index (Fin.last 2))).symm
      ((arcChainQ M hb1).curve (Fin.last 2) t) : M.B.exterior) : FlatTorus)) (-(v : ℂ)) (Iic 1) 1 := by
  refine ⟨3, by norm_num, ?_⟩
  have he := eps_of_one_le hb1
  have hd : HasDerivAt (fun t => (arcQ M 2 t - M.p₁) / eps b) (-(3 : ℝ) : ℂ) 1 := by
    have h := ((((PairZero.g3_hasDerivAt 1).add_const (sh M)).sub_const M.p₁).div_const
      ((eps b : ℝ) : ℂ))
    convert h using 1
    rw [he]; simp [x3', y3']; try norm_num
  have hc : ContinuousAt (fun t => ‖arcQ M 2 t - M.p₁‖) 1 :=
    (((arcQ_contDiff M 2).continuous.sub continuous_const).norm).continuousAt
  have h0 : ‖arcQ M 2 1 - M.p₁‖ < eps b := by
    rw [arcQ_two_one M hb1, he]; simp; norm_num [abs_of_pos]
  have hev : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), (fun t => M.B.first ((((extAtlasQ M).chart
      ((arcChainQ M hb1).index (Fin.last 2))).symm ((arcChainQ M hb1).curve (Fin.last 2) t) :
        M.B.exterior) : FlatTorus)) t = (arcQ M 2 t - M.p₁) / eps b := by
    have e1 : ∀ᶠ t in 𝓝 (1 : ℝ), ‖arcQ M 2 t - M.p₁‖ < eps b :=
      hc.eventually_lt continuousAt_const h0
    have e2 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := eventually_gt_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
      with t h1 h2 h3
    simp only [arcChainQ_index, arcChainQ_curve]
    rw [show (Fin.last 2 : Fin 3) = 2 from rfl, chartPt_val M hb1 2 ⟨h2.le, h3⟩, first_proj M h1.le]
  have hd' := hd.hasDerivWithinAt (s := Iic 1)
  push_cast at hd'
  refine hd'.congr_of_eventuallyEq hev ?_
  simp only [arcChainQ_index, arcChainQ_curve]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl, chartPt_val M hb1 2 (by simp), first_proj M h0.le]


/-! ### The image of the arc -/

/-- **The point set of the arc**: the images of the translated pieces. -/
theorem mem_arcImage {P : FlatTorus} :
    P ∈ chainImage (toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      (arcChainQ M hb1)) ↔ ∃ k : Fin 3, ∃ t ∈ Icc (0 : ℝ) 1, proj b hb (arcQ M k t) = P := by
  simp only [chainImage, mem_iUnion, mem_image]
  apply exists_congr; intro k
  apply exists_congr; intro t
  apply and_congr_right; intro _
  change (chartR b hb d (iQ M)).symm (arcQ M k t) = P ↔ _
  rw [chartR_symm, flatR_flat]

/-- The arc points have flat coordinates in the translated working box. -/
theorem arcQ_box (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    17 / 32 ≤ (arcQ M k t).re ∧ (arcQ M k t).re ≤ 33 / 32 + 3 / 64 ∧ M.h ≤ (arcQ M k t).im ∧
      (arcQ M k t).im ≤ M.h + 1 / 16 := by
  simp only [arcQ, add_re, sh_re, add_zero, add_im, sh_im]
  obtain ⟨h0, h1⟩ := ht
  fin_cases k
  · obtain ⟨hx1, hx2⟩ := PairZero.x1_bounds ⟨h0, h1⟩
    obtain ⟨hy1, hy2⟩ := PairZero.y1_bounds ⟨h0, h1⟩
    simp only [arcCurve, Fin.zero_eta, Matrix.cons_val_zero, g1, PairZero.mkC_re,
      PairZero.mkC_im]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hx1, hx2⟩ := PairZero.x2_bounds ⟨h0, h1⟩
    simp only [arcCurve, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hseg,
      PairZero.mkC_re, PairZero.mkC_im, y2]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hx1, hx2⟩ := PairZero.x3_bounds ⟨h0, h1⟩
    obtain ⟨hy1, hy2⟩ := PairZero.y3_bounds ⟨h0, h1⟩
    simp only [arcCurve, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, g3, PairZero.mkC_re, PairZero.mkC_im]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A cut point `p + ε x`, `0 ≤ x < 1/2`, on the arc lies at height `h` and forces an endpoint. -/
theorem cut_on_arc {p : ℂ} (hp : p = M.p₁ ∨ p = M.p₂) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2)
    {k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : proj b hb (arcQ M k t) = proj b hb (p + (eps b : ℂ) * x)) :
    (k = 0 ∧ t = 0 ∧ p = M.p₂ ∧ x = 1 / 2) ∨ (k = 2 ∧ t = 1 ∧ p = M.p₁ ∧ x = 1 / 2) := by
  have he := eps_of_one_le hb1
  obtain ⟨a1, a2, a3, a4⟩ := arcQ_box M hb1 k ht
  have hre : (p + (eps b : ℂ) * x).re = p.re + x / 16 := by
    rw [he]; simp; ring
  have him : (p + (eps b : ℂ) * x).im = M.h := by
    rcases hp with rfl | rfl <;> simp
  have hpre : p.re = 1 / 2 ∨ p.re = 1 := by
    rcases hp with rfl | rfl <;> simp
  have heq := eq_of_proj_eq h (by
      rw [hre, abs_lt]; rcases hpre with h' | h' <;> rw [h'] <;> constructor <;> linarith)
    (by rw [him, abs_lt]; constructor <;> linarith)
  have hi : (arcCurve k t).im = 3 / 4 := by
    have := congrArg Complex.im heq
    simp only [arcQ, add_im, sh_im, him] at this
    linarith
  have hr := congrArg Complex.re heq
  simp only [arcQ, add_re, sh_re, add_zero, hre] at hr
  rcases arcCurve_im_eq k ht hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [arcCurve_zero_zero_re] at hr
    rcases hpre with h' | h' <;> rw [h'] at hr <;> [exfalso; skip] <;> [linarith; skip]
    rcases hp with rfl | rfl
    · simp at h'
    · left; exact ⟨rfl, rfl, rfl, by linarith⟩
  · rw [arcCurve_two_one_re] at hr
    rcases hpre with h' | h' <;> rw [h'] at hr <;> [skip; exfalso] <;> [skip; linarith]
    rcases hp with rfl | rfl
    · right; exact ⟨rfl, rfl, rfl, by linarith⟩
    · simp at h'

theorem arcChainQ_avoid_first : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
    M.B.first.symm x ∉ chainImage (toBaseChain (torusAtlasR b hb d) M.B.exterior
      M.B.exterior_nonempty (arcChainQ M hb1)) := by
  intro x hx0 hx hmem
  obtain ⟨k, t, ht, h⟩ := (mem_arcImage M hb1).mp hmem
  rw [M.first_symm] at h
  rcases cut_on_arc M hb1 (Or.inl rfl) hx0 hx ht h with ⟨-, -, -, hx'⟩ | ⟨-, -, -, hx'⟩ <;>
    linarith

theorem arcChainQ_avoid_second : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
    M.B.second.symm x ∉ chainImage (toBaseChain (torusAtlasR b hb d) M.B.exterior
      M.B.exterior_nonempty (arcChainQ M hb1)) := by
  intro x hx0 hx hmem
  obtain ⟨k, t, ht, h⟩ := (mem_arcImage M hb1).mp hmem
  rw [M.second_symm] at h
  rcases cut_on_arc M hb1 (Or.inr rfl) hx0 hx ht h with ⟨-, -, -, hx'⟩ | ⟨-, -, -, hx'⟩ <;>
    linarith

/-! ### The arc geometry -/

/-- **The embedded C¹ crossing arc of the marked pair `M`** (cut radius `1/2`). -/
def arcGeomQ : ArcGeom (torusAtlasR b hb d) M.B (1 / 2) PairZero.hr_half PairZero.hr1_half where
  n := 2
  chain := arcChainQ M hb1
  start_eq := arcChainQ_start M hb1
  finish_eq := arcChainQ_finish M hb1
  regular := arcChainQ_regular M hb1
  velocity_join := arcChainQ_join M hb1
  injective := arcChainQ_injective M hb1
  finish_ne := arcChainQ_finish_ne M hb1
  start_dir := arcChainQ_start_dir M hb1
  finish_dir := arcChainQ_finish_dir M hb1
  avoid_first := arcChainQ_avoid_first M hb1
  avoid_second := arcChainQ_avoid_second M hb1

theorem arcGeomQ_chain : (arcGeomQ M hb1).chain = arcChainQ M hb1 := rfl

/-- The image of the arc. -/
theorem mem_arcGeomQ_image {P : FlatTorus} :
    P ∈ (arcGeomQ M hb1).image ↔ ∃ k : Fin 3, ∃ t ∈ Icc (0 : ℝ) 1, proj b hb (arcQ M k t) = P :=
  mem_arcImage M hb1

end ArithCoh.Jorgenson.Degeneration.TowerTorusArc
