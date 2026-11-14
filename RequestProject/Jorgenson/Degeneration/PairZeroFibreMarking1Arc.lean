module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Loop

/-!
# A C¹ crossing arc on the marked flat torus (`b = 1`)

On `torusBaseAtlas 1` (`ε = eps 1 = 1/16`, `p₁ = 1/2 + 3i/4`, `p₂ = 1 + 3i/4`), Codex's crossing
chain `cChain` (`S = p₂ + ε/2 ↑ C₂ = S + iε ← C₁′ = p₁ + ε/2 + iε ↓ E = p₁ + ε/2`) has corners.
We replace it by three C¹ polynomial segments in the flat chart `(true, true)`:

* `g1`: the cubic `S + 3ε t(1−t) + iε(3t² − 2t³)` from `S` to `C₂`; its velocity is the perfect
  square `3ε((1−t) + it)²` (`+3ε` at `S`, `−3ε` at `C₂`);
* `hseg`: the horizontal segment `C₂ → K = p₁ + ε/2 + 2ε + iε`, reparametrized by
  `t/2 + 3t²/2 − t³` (end speeds `3ε`);
* `g3`: the cubic `E + (2ε + iε)(1−t)²(1+2t) + 3ε t(1−t)(2t−1)` from `K` to `E`
  (velocity `−3ε` at both ends, real part of the velocity `< 0`).

All three stay in the target of the flat chart and in the exterior of the marked disks
(`g1_ext`, `hseg_ext`, `g3_ext`). `arcChain : ChartChain (extAtlas 1 one_pos) 2` and
**`smoothArc : CrossingArc (torusBase 1 one_pos) (torusBaseAtlas 1 one_pos) (1/2) …`**.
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

/-! ### Numerical data -/

theorem eps_one : eps 1 = 1 / 16 := by norm_num [eps]

theorem pt₁_one : pt₁ 1 = ((1 / 2 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I := by
  simp only [pt₁]; push_cast; ring

theorem pt₂_one : pt₂ 1 = ((1 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I := by
  simp only [pt₂]; push_cast; ring

/-- A complex curve from its real and imaginary parts. -/
def mkC (x y : ℝ → ℝ) (t : ℝ) : ℂ := (x t : ℂ) + (y t : ℂ) * I

@[simp] theorem mkC_re (x y : ℝ → ℝ) (t : ℝ) : (mkC x y t).re = x t := by simp [mkC]
@[simp] theorem mkC_im (x y : ℝ → ℝ) (t : ℝ) : (mkC x y t).im = y t := by simp [mkC]

theorem mkC_hasDerivAt {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (mkC x y) ((x' : ℂ) + (y' : ℂ) * I) t :=
  hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)

theorem mkC_contDiff {x y : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) :
    ContDiff ℝ 1 (mkC x y) := by
  unfold mkC
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

/-! ### The three segments -/

def x1 (t : ℝ) : ℝ := 33 / 32 + 3 / 16 * (t * (1 - t))
def y1 (t : ℝ) : ℝ := 3 / 4 + 1 / 16 * (3 * t ^ 2 - 2 * t ^ 3)
def x2 (t : ℝ) : ℝ := 33 / 32 - 3 / 8 * (t / 2 + 3 / 2 * t ^ 2 - t ^ 3)
def y2 (_ : ℝ) : ℝ := 13 / 16
def x3 (t : ℝ) : ℝ :=
  17 / 32 + 1 / 8 * ((1 - t) ^ 2 * (1 + 2 * t)) + 3 / 16 * (t * (1 - t) * (2 * t - 1))
def y3 (t : ℝ) : ℝ := 3 / 4 + 1 / 16 * ((1 - t) ^ 2 * (1 + 2 * t))

def x1' (t : ℝ) : ℝ := 3 / 16 * (1 - 2 * t)
def y1' (t : ℝ) : ℝ := 3 / 8 * (t * (1 - t))
def x2' (t : ℝ) : ℝ := -(3 / 8) * (1 / 2 + 3 * t - 3 * t ^ 2)
def x3' (t : ℝ) : ℝ := -(3 / 16) * (1 - 2 * t + 2 * t ^ 2)
def y3' (t : ℝ) : ℝ := -(3 / 8) * (t * (1 - t))

theorem x1_hasDerivAt (t : ℝ) : HasDerivAt x1 (x1' t) t := by
  have h := ((((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).const_mul
    (3 / 16 : ℝ)).const_add (33 / 32 : ℝ))
  convert h using 1
  simp [x1']; ring

theorem y1_hasDerivAt (t : ℝ) : HasDerivAt y1 (y1' t) t := by
  have h2 := hasDerivAt_pow 2 t
  have h3 := hasDerivAt_pow 3 t
  have h := (((h2.const_mul 3).sub (h3.const_mul 2)).const_mul (1 / 16 : ℝ)).const_add (3 / 4 : ℝ)
  convert h using 1
  simp [y1']; ring

theorem x2_hasDerivAt (t : ℝ) : HasDerivAt x2 (x2' t) t := by
  have h2 := hasDerivAt_pow 2 t
  have h3 := hasDerivAt_pow 3 t
  have h := ((((hasDerivAt_id t).div_const 2).add (h2.const_mul (3 / 2 : ℝ))).sub h3).const_mul
    (3 / 8 : ℝ) |>.const_sub (33 / 32 : ℝ)
  convert h using 1
  simp [x2']; ring

theorem y2_hasDerivAt (t : ℝ) : HasDerivAt y2 0 t := hasDerivAt_const t _

theorem x3_hasDerivAt (t : ℝ) : HasDerivAt x3 (x3' t) t := by
  have e : x3 = fun t : ℝ => 21 / 32 + (-3 / 16) * t + 3 / 16 * t ^ 2 + (-1 / 8) * t ^ 3 := by
    funext t; simp only [x3]; ring
  rw [e]
  have h2 := hasDerivAt_pow 2 t
  have h3 := hasDerivAt_pow 3 t
  have h := ((((hasDerivAt_id t).const_mul (-3 / 16 : ℝ)).const_add (21 / 32 : ℝ)).add
    (h2.const_mul (3 / 16 : ℝ))).add (h3.const_mul (-1 / 8 : ℝ))
  convert h using 1
  simp [x3']; ring

theorem y3_hasDerivAt (t : ℝ) : HasDerivAt y3 (y3' t) t := by
  have e : y3 = fun t : ℝ => 3 / 4 + 1 / 16 * (1 - 3 * t ^ 2 + 2 * t ^ 3) := by
    funext t; simp only [y3]; ring
  rw [e]
  have h2 := hasDerivAt_pow 2 t
  have h3 := hasDerivAt_pow 3 t
  have h := ((((hasDerivAt_const t (1 : ℝ)).sub (h2.const_mul 3)).add (h3.const_mul 2)).const_mul
    (1 / 16 : ℝ)).const_add (3 / 4 : ℝ)
  convert h using 1
  simp [y3']; ring

/-- The cubic `S → C₂`. -/
def g1 : ℝ → ℂ := mkC x1 y1
/-- The reparametrized horizontal segment `C₂ → K`. -/
def hseg : ℝ → ℂ := mkC x2 y2
/-- The cubic `K → E`. -/
def g3 : ℝ → ℂ := mkC x3 y3

theorem g1_hasDerivAt (t : ℝ) : HasDerivAt g1 ((x1' t : ℂ) + (y1' t : ℂ) * I) t :=
  mkC_hasDerivAt (x1_hasDerivAt t) (y1_hasDerivAt t)

theorem hseg_hasDerivAt (t : ℝ) : HasDerivAt hseg ((x2' t : ℂ) + ((0 : ℝ) : ℂ) * I) t :=
  mkC_hasDerivAt (x2_hasDerivAt t) (y2_hasDerivAt t)

theorem g3_hasDerivAt (t : ℝ) : HasDerivAt g3 ((x3' t : ℂ) + (y3' t : ℂ) * I) t :=
  mkC_hasDerivAt (x3_hasDerivAt t) (y3_hasDerivAt t)

theorem contDiff_of_hasDerivAt_poly {f : ℝ → ℝ} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hc : Continuous f') : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hf t).differentiableAt, ?_⟩
  have : deriv f = f' := funext fun t => (hf t).deriv
  rw [this]; exact hc

theorem g1_contDiff : ContDiff ℝ 1 g1 :=
  mkC_contDiff (contDiff_of_hasDerivAt_poly x1_hasDerivAt (by unfold x1'; fun_prop))
    (contDiff_of_hasDerivAt_poly y1_hasDerivAt (by unfold y1'; fun_prop))

theorem hseg_contDiff : ContDiff ℝ 1 hseg :=
  mkC_contDiff (contDiff_of_hasDerivAt_poly x2_hasDerivAt (by unfold x2'; fun_prop)) contDiff_const

theorem g3_contDiff : ContDiff ℝ 1 g3 :=
  mkC_contDiff (contDiff_of_hasDerivAt_poly x3_hasDerivAt (by unfold x3'; fun_prop))
    (contDiff_of_hasDerivAt_poly y3_hasDerivAt (by unfold y3'; fun_prop))

/-- The velocity of `g1` is the perfect square `3ε((1−t) + it)²`. -/
theorem g1_vel (t : ℝ) : (x1' t : ℂ) + (y1' t : ℂ) * I =
    (3 / 16 : ℂ) * (((1 - t : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 := by
  apply Complex.ext <;> simp [x1', y1', sq] <;> ring

/-! ### Endpoints -/

theorem g1_zero : g1 0 = ((33 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I := by
  simp [g1, mkC, x1, y1]

theorem g1_one : g1 1 = ((33 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp only [g1, mkC, x1, y1]; norm_num

theorem hseg_zero : hseg 0 = ((33 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp [hseg, mkC, x2, y2]

theorem hseg_one : hseg 1 = ((21 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp only [hseg, mkC, x2, y2]; norm_num

theorem g3_zero : g3 0 = ((21 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp only [g3, mkC, x3, y3]; norm_num

theorem g3_one : g3 1 = ((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I := by
  simp only [g3, mkC, x3, y3]; norm_num

theorem g1_one_eq_hseg_zero : g1 1 = hseg 0 := by rw [g1_one, hseg_zero]
theorem hseg_one_eq_g3_zero : hseg 1 = g3 0 := by rw [hseg_one, g3_zero]

/-! ### Coordinate bounds on `[0, 1]` -/

theorem x1_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 33 / 32 ≤ x1 t ∧ x1 t ≤ 33 / 32 + 3 / 64 := by
  obtain ⟨h0, h1⟩ := ht
  unfold x1; constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]

theorem y1_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 3 / 4 ≤ y1 t ∧ y1 t ≤ 13 / 16 := by
  obtain ⟨h0, h1⟩ := ht
  have hA : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold y1; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

theorem x2_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 21 / 32 ≤ x2 t ∧ x2 t ≤ 33 / 32 := by
  obtain ⟨h0, h1⟩ := ht
  have hA : 0 ≤ (1 - t) * (1 + t / 2 - t ^ 2) := mul_nonneg (by linarith) (by nlinarith)
  unfold x2; constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

theorem x3_sub (t : ℝ) : x3 t - 17 / 32 = (1 - t) * (1 / 8 - 1 / 16 * t + 1 / 8 * t ^ 2) := by
  unfold x3; ring

theorem x3_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 17 / 32 ≤ x3 t ∧ x3 t ≤ 21 / 32 := by
  obtain ⟨h0, h1⟩ := ht
  have hq : 0 < 1 / 8 - 1 / 16 * t + 1 / 8 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 4)]
  constructor
  · have := x3_sub t
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hq.le]
  · have e : x3 t - 21 / 32 = -(t / 16) * (2 * t ^ 2 - 3 * t + 3) := by unfold x3; ring
    have : 0 ≤ (t / 16) * (2 * t ^ 2 - 3 * t + 3) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (t - 3 / 4)])
    linarith

theorem y3_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 3 / 4 ≤ y3 t ∧ y3 t ≤ 13 / 16 := by
  obtain ⟨h0, h1⟩ := ht
  have e : y3 t = 3 / 4 + 1 / 16 * (1 - 3 * t ^ 2 + 2 * t ^ 3) := by unfold y3; ring
  rw [e]
  have hA : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  constructor <;> nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-! ### Exterior and chart membership -/

theorem norm_ge_of_lat_ne {l : ℂ} (hl : l ∈ (lat 1 one_pos).lattice) (h0 : l ≠ 0) : 1 ≤ ‖l‖ := by
  have := norm_ge_of_mem_lat 1 one_pos hl h0
  simpa using this

theorem far_all {W p : ℂ} (hfar : 1 / 64 < ‖W - p‖) (hre : |(W - p).re| ≤ 5 / 8)
    (him : |(W - p).im| ≤ 1 / 4) (l : ℂ) (hl : l ∈ (lat 1 one_pos).lattice) :
    eps 1 / 4 < ‖W - p - l‖ := by
  have he : eps 1 / 4 = 1 / 64 := by rw [eps_one]; norm_num
  rw [he]
  by_cases h0 : l = 0
  · subst h0; simpa using hfar
  · have h1 := norm_ge_of_lat_ne hl h0
    have hn : ‖W - p‖ ≤ 7 / 8 := by
      calc ‖W - p‖ ≤ |(W - p).re| + |(W - p).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 7 / 8 := by linarith
    have : ‖l‖ ≤ ‖W - p - l‖ + ‖W - p‖ := by
      calc ‖l‖ = ‖(W - p) - (W - p - l)‖ := by congr 1; ring
        _ ≤ ‖W - p‖ + ‖W - p - l‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith

/-- **Exterior criterion in the working box** `33/64 ≤ Re ≤ 9/8`, `11/16 ≤ Im ≤ 7/8`. -/
theorem mem_ext_box {W : ℂ} (hr1 : 33 / 64 ≤ W.re) (hr2 : W.re ≤ 9 / 8) (hi1 : 11 / 16 ≤ W.im)
    (hi2 : W.im ≤ 7 / 8) (h₁ : 1 / 64 < ‖W - pt₁ 1‖) (h₂ : 1 / 64 < ‖W - pt₂ 1‖) :
    proj 1 one_pos W ∈ ext 1 one_pos := by
  apply mem_exterior_of_far 1 one_pos
  · refine far_all h₁ ?_ ?_
    · rw [pt₁_one]; simp only [sub_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
      rw [abs_le]; constructor <;> linarith
    · rw [pt₁_one]; simp only [sub_im, add_im, ofReal_re, mul_im, I_re, ofReal_im, I_im]
      rw [abs_le]; constructor <;> linarith
  · refine far_all h₂ ?_ ?_
    · rw [pt₂_one]; simp only [sub_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
      rw [abs_le]; constructor <;> linarith
    · rw [pt₂_one]; simp only [sub_im, add_im, ofReal_re, mul_im, I_re, ofReal_im, I_im]
      rw [abs_le]; constructor <;> linarith

theorem lt_norm_of_re {z : ℂ} {a : ℝ} (h : a < |z.re|) : a < ‖z‖ :=
  h.trans_le (Complex.abs_re_le_norm z)

theorem lt_norm_of_im {z : ℂ} {a : ℝ} (h : a < |z.im|) : a < ‖z‖ :=
  h.trans_le (Complex.abs_im_le_norm z)

theorem sub_pt₁_re (W : ℂ) : (W - pt₁ 1).re = W.re - 1 / 2 := by
  rw [pt₁_one]; simp
theorem sub_pt₁_im (W : ℂ) : (W - pt₁ 1).im = W.im - 3 / 4 := by
  rw [pt₁_one]; simp
theorem sub_pt₂_re (W : ℂ) : (W - pt₂ 1).re = W.re - 1 := by
  rw [pt₂_one]; simp
theorem sub_pt₂_im (W : ℂ) : (W - pt₂ 1).im = W.im - 3 / 4 := by
  rw [pt₂_one]; simp

/-- The flat chart of the arc. -/
abbrev kW : Bool × Bool := (true, true)

theorem mem_target_box {W : ℂ} (hr1 : 1 / 2 < W.re) (hr2 : W.re < 3 / 2) (hi1 : 1 / 2 < W.im)
    (hi2 : W.im < 3 / 2) : W ∈ (torusChart 0 1 one_pos kW).target := by
  rw [mem_torusChart_target' 1 one_pos]
  simp only [offset]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_extTarget {W : ℂ} (hr1 : 33 / 64 ≤ W.re) (hr2 : W.re ≤ 9 / 8) (hi1 : 11 / 16 ≤ W.im)
    (hi2 : W.im ≤ 7 / 8) (h₁ : 1 / 64 < ‖W - pt₁ 1‖) (h₂ : 1 / 64 < ‖W - pt₂ 1‖) :
    W ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  refine openAtlas_mem_target 1 one_pos (i := Sum.inl kW)
    (mem_target_box (by linarith) (by linarith) (by linarith) (by linarith)) ?_
  rw [flat_inl]
  exact mem_ext_box hr1 hr2 hi1 hi2 h₁ h₂

theorem g1_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g1 t ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  obtain ⟨hx1, hx2⟩ := x1_bounds ht
  obtain ⟨hy1, hy2⟩ := y1_bounds ht
  simp only [g1] at *
  refine mem_extTarget (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (lt_norm_of_re ?_) (lt_norm_of_re ?_)
  · rw [sub_pt₁_re, mkC_re, abs_of_pos (by linarith)]; linarith
  · rw [sub_pt₂_re, mkC_re, abs_of_pos (by linarith)]; linarith

theorem hseg_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    hseg t ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  obtain ⟨hx1, hx2⟩ := x2_bounds ht
  simp only [hseg] at *
  refine mem_extTarget (by simp; linarith) (by simp; linarith) (by simp [y2]; norm_num)
    (by simp [y2]; norm_num) (lt_norm_of_im ?_) (lt_norm_of_im ?_)
  · rw [sub_pt₁_im, mkC_im]; simp [y2]; norm_num [abs_of_pos]
  · rw [sub_pt₂_im, mkC_im]; simp [y2]; norm_num [abs_of_pos]

theorem g3_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g3 t ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  obtain ⟨hx1, hx2⟩ := x3_bounds ht
  obtain ⟨hy1, hy2⟩ := y3_bounds ht
  simp only [g3] at *
  refine mem_extTarget (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (lt_norm_of_re ?_) (lt_norm_of_re ?_)
  · rw [sub_pt₁_re, mkC_re, abs_of_pos (by linarith)]; linarith
  · rw [sub_pt₂_re, mkC_re, abs_of_neg (by linarith)]; linarith

/-! ### The base chain and the crossing arc -/

def arcIdx : Fin 3 → (extAtlas 1 one_pos).ι := fun _ => Sum.inl kW
def arcCurve : Fin 3 → ℝ → ℂ := ![g1, hseg, g3]

theorem arcCurve_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCurve k t ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  fin_cases k
  · exact g1_mem ht
  · exact hseg_mem ht
  · exact g3_mem ht

theorem extAtlas_symm_kW {W : ℂ} (hW : W ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target) :
    (((extAtlas 1 one_pos).chart (Sum.inl kW)).symm W : FlatTorus) = proj 1 one_pos W := by
  rw [extAtlas_symm_val 1 one_pos _ hW, flat_inl]

theorem extAtlas_symm_eq {W W' : ℂ} (_hW : W ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target)
    (_hW' : W' ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target) (h : W = W') :
    ((extAtlas 1 one_pos).chart (Sum.inl kW)).symm W =
      ((extAtlas 1 one_pos).chart (Sum.inl kW)).symm W' := by
  subst h; rfl

/-- **The smoothed crossing chain** `g1 · hseg · g3` in the flat chart `(true, true)`. -/
def arcChain : ChartChain (extAtlas 1 one_pos) 2 where
  index := arcIdx
  curve := arcCurve
  smooth k := by
    fin_cases k
    · exact g1_contDiff
    · exact hseg_contDiff
    · exact g3_contDiff
  mem k t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    exact arcCurve_mem k ht
  join k := by
    fin_cases k
    · exact extAtlas_symm_eq (g1_mem (by simp)) (hseg_mem (by simp)) g1_one_eq_hseg_zero
    · exact extAtlas_symm_eq (hseg_mem (by simp)) (g3_mem (by simp)) hseg_one_eq_g3_zero

theorem arcChain_index (k : Fin 3) : arcChain.index k = Sum.inl kW := rfl
theorem arcChain_curve0 : arcChain.curve 0 = g1 := rfl
theorem arcChain_curve1 : arcChain.curve 1 = hseg := rfl
theorem arcChain_curve2 : arcChain.curve 2 = g3 := rfl

theorem arcChain_start_val : (arcChain.start : FlatTorus) = proj 1 one_pos (g1 0) :=
  extAtlas_symm_kW (g1_mem (by simp))

theorem arcChain_finish_val : (arcChain.finish : FlatTorus) = proj 1 one_pos (g3 1) :=
  extAtlas_symm_kW (g3_mem (by simp))

theorem hr_half : (1 / 4 : ℝ) < 1 / 2 := by norm_num
theorem hr1_half : (1 / 2 : ℝ) < 1 := by norm_num

/-- **The smooth crossing arc** of the marked torus (`r = 1/2`). -/
def smoothArc : CrossingArc (torusBase 1 one_pos) (torusBaseAtlas 1 one_pos) (1 / 2) hr_half
    hr1_half where
  n := 2
  chain := arcChain
  start_eq := by
    apply Subtype.ext
    rw [arcChain_start_val]
    change _ = (torusBase 1 one_pos).second.symm ((1 / 2 : ℝ) : ℂ)
    rw [second_symm, g1_zero, pt₂_one, eps_one]
    congr 1; push_cast; ring
  finish_eq := by
    apply Subtype.ext
    rw [arcChain_finish_val]
    change _ = (torusBase 1 one_pos).first.symm ((1 / 2 : ℝ) : ℂ)
    rw [first_symm, g3_one, pt₁_one, eps_one]
    congr 1; push_cast; ring

end ArithCoh.Jorgenson.Degeneration.PairZero
