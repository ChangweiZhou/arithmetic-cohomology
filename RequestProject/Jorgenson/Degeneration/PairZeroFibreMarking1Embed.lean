module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Loop

/-!
# The new B-loop of the torus fibre is embedded

* the planar arc `g1 · hseg · g3` is injective on `Fin 3 × [0, 1)` (`arc_inj`): `Im g1` increases
  strictly below `13/16`, `hseg` runs on `Im = 13/16` with `Re` strictly decreasing and `> 21/32`,
  `Im g3` decreases strictly and `Re g3 ≤ 21/32`;
* the neck segment `nk1` is real, strictly decreasing, with values in `(2s, 1/2]` on `[0, 1)`;
* an arc point is never glued to a neck point of the loop (`arc_ne_neck`): a glued point lies on
  `Im W = 3/4` at distance `≤ 1/32` (first branch, `Re W ∈ (1/2, 17/32]`) or `< 1/32` (second
  branch, `Re W ∈ [1, 33/32)`) of a marked point, which only the endpoints of the arc do.

**`b1Loop τ hs hs0 hb : EmbeddedLoop (T1Fib τ)`**.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-! ### Monotonicity of the coordinates -/

theorem y1_strictMonoOn : StrictMonoOn y1 (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t _ => (y1_hasDerivAt t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(y1_hasDerivAt t).deriv]
  unfold y1'
  exact mul_pos (by norm_num) (mul_pos ht.1 (by linarith [ht.2]))

theorem x2_strictAntiOn : StrictAntiOn x2 (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun t _ => (x2_hasDerivAt t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(x2_hasDerivAt t).deriv]
  unfold x2'
  nlinarith [ht.1, ht.2]

theorem y3_strictAntiOn : StrictAntiOn y3 (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun t _ => (y3_hasDerivAt t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  rw [(y3_hasDerivAt t).deriv]
  unfold y3'
  nlinarith [mul_pos ht.1 (by linarith [ht.2] : (0 : ℝ) < 1 - t)]

theorem Ico_sub_Icc {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht

theorem one_mem_Icc01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
theorem zero_mem_Icc01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

theorem y1_lt {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : y1 t < 13 / 16 := by
  have := y1_strictMonoOn (Ico_sub_Icc ht) one_mem_Icc01 ht.2
  simp only [y1] at this ⊢; norm_num at this; linarith

theorem y1_gt {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h0 : t ≠ 0) : 3 / 4 < y1 t := by
  have := y1_strictMonoOn zero_mem_Icc01 (Ico_sub_Icc ht) (lt_of_le_of_ne ht.1 (Ne.symm h0))
  simp only [y1] at this ⊢; norm_num at this; linarith

theorem x2_gt {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 21 / 32 < x2 t := by
  have := x2_strictAntiOn (Ico_sub_Icc ht) one_mem_Icc01 ht.2
  simp only [x2] at this ⊢; norm_num at this; linarith

theorem y3_gt {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 3 / 4 < y3 t := by
  have := y3_strictAntiOn (Ico_sub_Icc ht) one_mem_Icc01 ht.2
  simp only [y3] at this ⊢; norm_num at this; linarith

/-! ### The planar arc is injective -/

theorem arcCurve_re (j : Fin 3) (t : ℝ) :
    (arcCurve j t).re = ![x1, x2, x3] j t := by
  fin_cases j <;> simp [arcCurve, g1, hseg, g3]

theorem arcCurve_im (j : Fin 3) (t : ℝ) :
    (arcCurve j t).im = ![y1, y2, y3] j t := by
  fin_cases j <;> simp [arcCurve, g1, hseg, g3]

theorem arc_inj (j k : Fin 3) {a c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hc : c ∈ Ico (0 : ℝ) 1)
    (h : arcCurve j a = arcCurve k c) : j = k ∧ a = c := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [arcCurve_re, arcCurve_re] at hre
  rw [arcCurve_im, arcCurve_im] at him
  have hx1a := x1_bounds (Ico_sub_Icc ha)
  have hx1c := x1_bounds (Ico_sub_Icc hc)
  have hx3a := x3_bounds (Ico_sub_Icc ha)
  have hx3c := x3_bounds (Ico_sub_Icc hc)
  have hx2a := x2_gt ha
  have hx2c := x2_gt hc
  have hy1a := y1_lt ha
  have hy1c := y1_lt hc
  fin_cases j <;> fin_cases k <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, y2, Matrix.vecHead,
    Matrix.vecTail, Function.comp, Fin.succ_zero_eq_one] at hre him ⊢
  · exact ⟨trivial, y1_strictMonoOn.injOn (Ico_sub_Icc ha) (Ico_sub_Icc hc) him⟩
  · linarith
  · linarith
  · linarith
  · exact ⟨trivial, x2_strictAntiOn.injOn (Ico_sub_Icc ha) (Ico_sub_Icc hc) hre⟩
  · linarith
  · linarith
  · linarith
  · exact ⟨trivial, y3_strictAntiOn.injOn (Ico_sub_Icc ha) (Ico_sub_Icc hc) him⟩

/-! ### The neck segment -/

section Neck

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

include hs hs0 in
theorem nk1_real (t : ℝ) :
    nk1 τ s t = ((1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t) : ℝ) : ℂ) :=
  neckCrossing_real τ hs hs0 (1 / 2) hr_half _

include hs hs0 in
theorem exp_nL_half : Real.exp (nL s (1 / 2)) = 4 * s := by
  rw [nL, Real.exp_sub, Real.exp_log hs0, show (2 : ℝ) * Real.log (1 / 2) = Real.log ((1 / 2) ^ 2)
    by rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
  ring

include hs hs0 hb in
theorem nk1_range {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    2 * s < 1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t) ∧
      1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t) ≤ 1 / 2 := by
  have hL := nL_half_neg τ hs hs0
  have hb0 := bet_pos τ hs hs0
  have hh := herm_mem hb0 hb0 hb (Ico_sub_Icc ht)
  have hh1 := herm_lt_one hb0 hb0 hb ht
  constructor
  · have : nL s (1 / 2) < nL s (1 / 2) * herm (bet s) (bet s) t := by nlinarith [hh.1]
    have := Real.exp_lt_exp.mpr this
    rw [exp_nL_half τ hs hs0] at this
    linarith
  · have : nL s (1 / 2) * herm (bet s) (bet s) t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le hh.1
    have := Real.exp_le_one_iff.mpr this
    linarith

include hs hs0 hb in
theorem nk1_inj {a c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hc : c ∈ Ico (0 : ℝ) 1)
    (h : nk1 τ s a = nk1 τ s c) : a = c := by
  rw [nk1_real τ hs hs0, nk1_real τ hs hs0] at h
  have h' : Real.exp (nL s (1 / 2) * herm (bet s) (bet s) a) =
      Real.exp (nL s (1 / 2) * herm (bet s) (bet s) c) := by
    have := Complex.ofReal_injective h; linarith
  have h'' := Real.exp_injective h'
  have hL := (nL_half_neg τ hs hs0).ne
  have hh : herm (bet s) (bet s) a = herm (bet s) (bet s) c := mul_left_cancel₀ hL h''
  have hb0 := bet_pos τ hs hs0
  exact (herm_strictMonoOn hb0 hb0 hb).injOn (Ico_sub_Icc ha) (Ico_sub_Icc hc) hh

end Neck

/-! ### Arc points are not glued to the neck segment -/

theorem lat_small {l : ℂ} (hl : l ∈ (lat 1 one_pos).lattice) (h1 : |l.re| < 1) (h2 : |l.im| < 1) :
    l = 0 := by
  obtain ⟨m, n, hm, hn⟩ := lat_re_im 1 one_pos hl
  rw [hm, abs_lt] at h1
  rw [hn, abs_lt] at h2
  have hm0 : m = 0 := by
    have a : (-1 : ℝ) < m := h1.1
    have b : (m : ℝ) < 1 := h1.2
    have : -1 < m := by exact_mod_cast a
    have : m < 1 := by exact_mod_cast b
    omega
  have hn0 : n = 0 := by
    have a : (-1 : ℝ) < n := by linarith [h2.1]
    have b : (n : ℝ) < 1 := by linarith [h2.2]
    have : -1 < n := by exact_mod_cast a
    have : n < 1 := by exact_mod_cast b
    omega
  apply Complex.ext
  · rw [hm, hm0]; simp
  · rw [hn, hn0]; simp

/-- A point of the arc box glued to a marked chart value `u` (`|u| < 1`) is `p + u/16`. -/
theorem eq_of_proj_eq {W p u : ℂ} (hu : ‖u‖ < 1)
    (hre : |(W - p).re| ≤ 5 / 8) (him : |(W - p).im| ≤ 1 / 8)
    (h : proj 1 one_pos (p + (1 / 16 : ℂ) * u) = proj 1 one_pos W) :
    W = p + (1 / 16 : ℂ) * u := by
  have hl := (proj_eq_proj_iff 1 one_pos).mp h
  have hsmall : ‖(1 / 16 : ℂ) * u‖ < 1 / 16 := by rw [norm_mul]; norm_num; linarith
  have h1 := (Complex.abs_re_le_norm _).trans_lt hsmall
  have h2 := (Complex.abs_im_le_norm _).trans_lt hsmall
  have h0 := lat_small hl (by
      have e : (W - (p + (1 / 16 : ℂ) * u)).re = (W - p).re - ((1 / 16 : ℂ) * u).re := by
        simp only [sub_re, add_re]; ring
      rw [e]; rw [abs_lt] at h1 ⊢; rw [abs_le] at hre; constructor <;> linarith)
    (by
      have e : (W - (p + (1 / 16 : ℂ) * u)).im = (W - p).im - ((1 / 16 : ℂ) * u).im := by
        simp only [sub_im, add_im]; ring
      rw [e]; rw [abs_lt] at h1 h2 ⊢; rw [abs_le] at him; constructor <;> linarith)
  exact (sub_eq_zero.mp h0)

section Glue

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

theorem first_symm_eq' (u : ℂ) :
    B1.first.symm u = proj 1 one_pos (pt₁ 1 + (1 / 16 : ℂ) * u) := by
  rw [first_symm, eps_one]
  push_cast
  ring_nf

include hs hs0 hb in
theorem arc_ne_neck (j : Fin 3) {a c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hc : c ∈ Ico (0 : ℝ) 1)
    (hz : nk1 τ s c ∈ τ.neck) :
    exteriorInclusion B1 τ (((extAtlas 1 one_pos).chart (Sum.inl kW)).symm (arcCurve j a)) ≠
      neckInclusion B1 τ ⟨nk1 τ s c, hz⟩ := by
  intro h
  set W := arcCurve j a with hWdef
  have hWt : W ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := arcCurve_mem j (Ico_sub_Icc ha)
  set x := ((extAtlas 1 one_pos).chart (Sum.inl kW)).symm W with hxdef
  have hxv : (x : FlatTorus) = proj 1 one_pos W := extAtlas_symm_kW hWt
  obtain ⟨hov, hval⟩ := (OpenGluing.left_eq_right (overlap B1 τ) x ⟨nk1 τ s c, hz⟩).mp h
  obtain ⟨hr1, hr2⟩ := nk1_range τ hs hs0 hb hc
  set v : ℝ := 1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) c) with hv
  have hnk : nk1 τ s c = (v : ℂ) := nk1_real τ hs hs0 c
  -- coordinates of the arc point
  have hre : (17 / 32 : ℝ) ≤ W.re ∧ W.re ≤ 33 / 32 + 3 / 64 := by
    rw [hWdef, arcCurve_re]
    have := x1_bounds (Ico_sub_Icc ha); have := x2_bounds (Ico_sub_Icc ha)
    have := x3_bounds (Ico_sub_Icc ha)
    fin_cases j <;> simp <;> constructor <;> linarith
  have him : (3 / 4 : ℝ) ≤ W.im ∧ W.im ≤ 13 / 16 := by
    rw [hWdef, arcCurve_im]
    have := y1_bounds (Ico_sub_Icc ha); have := y3_bounds (Ico_sub_Icc ha)
    fin_cases j <;> refine ⟨?_, ?_⟩ <;> norm_num [y2] <;> linarith
  -- the only arc points on `Im = 3/4`
  have hon : W.im = 3 / 4 → j = 0 ∧ a = 0 := by
    intro hi
    rw [hWdef, arcCurve_im] at hi
    fin_cases j
    · refine ⟨rfl, ?_⟩
      by_contra ha0
      have := y1_gt ha ha0
      simp at hi; linarith
    · simp [y2] at hi; norm_num at hi
    · have := y3_gt ha
      simp at hi; linarith
  rw [overlap_source] at hov
  rcases hov with hf | hsec
  · rw [overlap_first B1 τ x hf] at hval
    have hv1 := congrArg Subtype.val hval
    rw [firstBranch_apply _ _ _ hf] at hv1
    obtain ⟨hsrc, hlt⟩ := firstBranch_source B1 τ x hf
    have hsym0 : B1.first.symm (B1.first x) = x := B1.first.left_inv hsrc
    have hsym : proj 1 one_pos (pt₁ 1 + (1 / 16 : ℂ) * B1.first x) = proj 1 one_pos W :=
      (first_symm_eq' _).symm.trans (hsym0.trans hxv)
    have hWeq := eq_of_proj_eq (W := W) (p := pt₁ 1) (u := B1.first x) hlt (by rw [sub_pt₁_re, abs_le]; constructor <;> linarith)
      (by rw [sub_pt₁_im, abs_le]; constructor <;> linarith) hsym
    have hv1' : B1.first x = (v : ℂ) := hv1.trans hnk
    rw [hv1'] at hWeq
    have hi : W.im = 3 / 4 := by rw [hWeq, pt₁_one]; simp
    obtain ⟨rfl, rfl⟩ := hon hi
    have hr : W.re = 1 / 2 + v / 16 := by rw [hWeq, pt₁_one]; simp; ring
    rw [hWdef, arcCurve_re] at hr
    simp [x1] at hr
    linarith
  · rw [overlap_second B1 τ x hsec] at hval
    have hv1 := congrArg Subtype.val hval
    rw [secondBranch_apply _ _ _ hsec] at hv1
    obtain ⟨hsrc, hlt⟩ := secondBranch_source B1 τ x hsec
    have hsym0 : B1.second.symm (B1.second x) = x := B1.second.left_inv hsrc
    have hsym : proj 1 one_pos (pt₂ 1 + (1 / 16 : ℂ) * B1.second x) = proj 1 one_pos W :=
      (second_symm_eq _).symm.trans (hsym0.trans hxv)
    have hWeq := eq_of_proj_eq (W := W) (p := pt₂ 1) (u := B1.second x) hlt (by rw [sub_pt₂_re, abs_le]; constructor <;> linarith)
      (by rw [sub_pt₂_im, abs_le]; constructor <;> linarith) hsym
    have hv1' : τ.value / B1.second x = (v : ℂ) := hv1.trans hnk
    have hB0 : B1.second x ≠ 0 := by
      intro h0; rw [h0, div_zero] at hv1'
      have : v = 0 := by exact_mod_cast hv1'.symm
      linarith
    have hBx : B1.second x = ((s / v : ℝ) : ℂ) := by
      have hv1 := hv1'
      rw [hs] at hv1
      have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by linarith)
      rw [div_eq_iff hB0] at hv1
      push_cast
      rw [eq_div_iff hvC]
      linear_combination -hv1
    rw [hBx] at hWeq
    have hi : W.im = 3 / 4 := by rw [hWeq, pt₂_one]; simp
    obtain ⟨rfl, rfl⟩ := hon hi
    have hr : W.re = 1 + s / v / 16 := by rw [hWeq, pt₂_one]; simp; ring
    rw [hWdef, arcCurve_re] at hr
    simp [x1] at hr
    have hvpos : 0 < v := by linarith
    have : s / v < 1 / 2 := by rw [div_lt_iff₀ hvpos]; linarith
    linarith

end Glue

/-! ### The embedded loop -/

section Loop

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

theorem b1_pt_cs (j : Fin 3) (t : ℝ) :
    ((T1Fib τ).chart ((b1Chain τ hs hs0 hb).index j.castSucc)).symm
        ((b1Chain τ hs hs0 hb).curve j.castSucc t) =
      exteriorInclusion B1 τ (((extAtlas 1 one_pos).chart (Sum.inl kW)).symm (arcCurve j t)) := by
  rw [b1Chain_index_cs, b1Chain_curve_cs]
  rfl

theorem b1_pt_last {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((T1Fib τ).chart ((b1Chain τ hs hs0 hb).index (Fin.last 3))).symm
        ((b1Chain τ hs hs0 hb).curve (Fin.last 3) t) =
      neckInclusion B1 τ ⟨nk1 τ s t, nk1_mem τ hs hs0 hb ht⟩ := by
  rw [b1Chain_index_last, b1Chain_curve_last]
  exact T1Fib_inr_symm τ _

theorem b1_injective : ∀ (k l : Fin (3 + 1)) (a c : ℝ), a ∈ Ico (0 : ℝ) 1 → c ∈ Ico (0 : ℝ) 1 →
    ((T1Fib τ).chart ((b1Chain τ hs hs0 hb).index k)).symm ((b1Chain τ hs hs0 hb).curve k a) =
      ((T1Fib τ).chart ((b1Chain τ hs hs0 hb).index l)).symm ((b1Chain τ hs hs0 hb).curve l c) →
    k = l ∧ a = c := by
  intro k l a c ha hc h
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last =>
      rw [b1_pt_last τ hs hs0 hb (Ico_sub_Icc ha), b1_pt_last τ hs hs0 hb (Ico_sub_Icc hc)] at h
      have h' := congrArg Subtype.val (OpenGluing.right_injective _ h)
      exact ⟨rfl, nk1_inj τ hs hs0 hb ha hc h'⟩
    | cast j =>
      rw [b1_pt_last τ hs hs0 hb (Ico_sub_Icc ha), b1_pt_cs] at h
      exact absurd h.symm (arc_ne_neck τ hs hs0 hb j hc ha _)
  | cast i =>
    induction l using Fin.lastCases with
    | last =>
      rw [b1_pt_cs, b1_pt_last τ hs hs0 hb (Ico_sub_Icc hc)] at h
      exact absurd h (arc_ne_neck τ hs hs0 hb i ha hc _)
    | cast j =>
      rw [b1_pt_cs, b1_pt_cs] at h
      have h1 := OpenGluing.left_injective _ h
      have h2 := congrArg Subtype.val h1
      rw [extAtlas_symm_kW (arcCurve_mem i (Ico_sub_Icc ha)),
        extAtlas_symm_kW (arcCurve_mem j (Ico_sub_Icc hc))] at h2
      have hti := (extAtlas_symm_kW (arcCurve_mem i (Ico_sub_Icc ha)))
      have hW : arcCurve i a = arcCurve j c := by
        have ha' := openAtlas_target 1 one_pos _ (arcCurve_mem i (Ico_sub_Icc ha))
        have hc' := openAtlas_target 1 one_pos _ (arcCurve_mem j (Ico_sub_Icc hc))
        rw [← torusChart_proj ha'.1, ← torusChart_proj hc'.1]
        exact congrArg _ h2
      obtain ⟨rfl, rfl⟩ := arc_inj i j ha hc hW
      exact ⟨rfl, rfl⟩

/-- **The new B-loop of the plumbed torus fibre, as an embedded C¹ loop.** -/
def b1Loop : ArithCoh.Theta.EmbeddedLoop (T1Fib τ) where
  len := 3
  chain := b1Chain τ hs hs0 hb
  closed := b1Chain_closed τ hs hs0 hb
  regular := b1_regular τ hs hs0 hb
  velocity_join := b1_join τ hs hs0 hb
  velocity_seam := b1_seam τ hs hs0 hb
  injective := b1_injective τ hs hs0 hb

theorem b1Loop_chain : (b1Loop τ hs hs0 hb).chain = b1Chain τ hs hs0 hb := rfl

end Loop

end ArithCoh.Jorgenson.Degeneration.PairZero
