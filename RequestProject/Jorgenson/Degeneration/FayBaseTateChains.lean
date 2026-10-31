module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateAtlas
public import RequestProject.Jorgenson.Degeneration.FayCrossingCyclePeriods

/-!
# Exterior criteria, segment chains, and the A-, B- and crossing cycles of the flat base

On the marked flat torus `torusBase b hb` (`FayBaseTateAtlas`):

* `mem_exterior_of_far`: a point at flat distance `> ε/4` from `p₁ + Λ` and `p₂ + Λ` lies in the
  exterior; `notMem_lat_of_deleted`: no exterior point is congruent to `pₖ + εu`, `|u| ≤ 1/4`;
* `segChain`: a chart chain of straight flat segments in the flat charts, with
  `segChain_integral`: the integral of `flatDifferential f` is `∑ₖ ∫₀¹ Dₖ f(Wₖ + t Dₖ) dt`;
* `aChain` (`Im W = b/4`, `Re W : 1/4 → 5/4`), `bChain` (`Re W = 1/4`, `Im W : b/4 → 5b/4`) —
  both closed — with `aChain_integral`, `bChain_integral` as edge integrals;
* `crossingArc r`: an exterior chain from the second cut point `p₂ + εr` to the first cut point
  `p₁ + εr`, on which `dW` integrates to `p₁ - p₂`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

variable (b : ℝ) (hb : 0 < b)

/-- The exterior of the marked flat base. -/
abbrev ext : TopologicalSpace.Opens FlatTorus := (torusBase b hb).exterior

abbrev extAtlas : FiniteHolAtlas (ext b hb) :=
  openAtlas (torusBaseAtlas b hb) (ext b hb) (torusBase b hb).exterior_nonempty

/-! ### Exterior criteria -/

theorem first_symm (u : ℂ) : (torusBase b hb).first.symm u = proj b hb (pt₁ b + eps b * u) :=
  baseChart_symm b hb markedFirst u

theorem second_symm (u : ℂ) : (torusBase b hb).second.symm u = proj b hb (pt₂ b + eps b * u) :=
  baseChart_symm b hb markedSecond u

theorem mem_deleted_iff_aux {p : ℂ} {W : ℂ}
    (h : ∃ u : ℂ, ‖u‖ ≤ 1 / 4 ∧ proj b hb W = proj b hb (p + eps b * u)) :
    ∃ l ∈ (lat b hb).lattice, ‖W - p - l‖ ≤ eps b / 4 := by
  obtain ⟨u, hu, he⟩ := h
  have hl := (proj_eq_proj_iff b hb).mp he
  refine ⟨-(p + eps b * u - W), neg_mem hl, ?_⟩
  rw [show W - p - -(p + eps b * u - W) = eps b * u by ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (eps_pos b hb)]
  nlinarith [eps_pos b hb]

/-- **Exterior criterion.** -/
theorem mem_exterior_of_far {W : ℂ}
    (h₁ : ∀ l ∈ (lat b hb).lattice, eps b / 4 < ‖W - pt₁ b - l‖)
    (h₂ : ∀ l ∈ (lat b hb).lattice, eps b / 4 < ‖W - pt₂ b - l‖) :
    proj b hb W ∈ ext b hb := by
  rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
  · rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [first_symm] at he
    obtain ⟨l, hl, hn⟩ := mem_deleted_iff_aux b hb ⟨u, hu, he.symm⟩
    exact absurd (h₁ l hl) (not_lt.mpr hn)
  · rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [second_symm] at he
    obtain ⟨l, hl, hn⟩ := mem_deleted_iff_aux b hb ⟨u, hu, he.symm⟩
    exact absurd (h₂ l hl) (not_lt.mpr hn)

/-- Distance from a real number to the integers. -/
theorem le_abs_sub_int {x δ : ℝ} (k : ℤ) (h1 : k + δ ≤ x) (h2 : x ≤ k + 1 - δ) (m : ℤ) :
    δ ≤ |x - m| := by
  rcases le_or_gt m k with hm | hm
  · have : (m : ℝ) ≤ k := by exact_mod_cast hm
    exact le_abs.mpr (Or.inl (by linarith))
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
    exact le_abs.mpr (Or.inr (by linarith))

theorem far_of_re {W p : ℂ} {δ : ℝ} (k : ℤ) (h1 : k + δ ≤ (W - p).re) (h2 : (W - p).re ≤ k + 1 - δ)
    (l : ℂ) (hl : l ∈ (lat b hb).lattice) : δ ≤ ‖W - p - l‖ := by
  obtain ⟨m, n, hm, -⟩ := lat_re_im b hb hl
  calc δ ≤ |(W - p).re - m| := le_abs_sub_int k h1 h2 m
    _ = |(W - p - l).re| := by simp only [sub_re, hm]
    _ ≤ ‖W - p - l‖ := Complex.abs_re_le_norm _

theorem far_of_im {W p : ℂ} {δ : ℝ} (k : ℤ) (h1 : k * b + δ * b ≤ (W - p).im)
    (h2 : (W - p).im ≤ k * b + b - δ * b) (l : ℂ) (hl : l ∈ (lat b hb).lattice) :
    δ * b ≤ ‖W - p - l‖ := by
  obtain ⟨m, n, -, hn⟩ := lat_re_im b hb hl
  have h1' : k + δ ≤ (W - p).im / b := by rw [le_div_iff₀ hb]; linarith
  have h2' : (W - p).im / b ≤ k + 1 - δ := by rw [div_le_iff₀ hb]; linarith
  calc δ * b ≤ |(W - p).im / b - n| * b := by
        gcongr; exact le_abs_sub_int k h1' h2' n
    _ = |(W - p - l).im| := by
        simp only [sub_im, hn]
        rw [show W.im - p.im - n * b = ((W.im - p.im) / b - n) * b by field_simp, abs_mul,
          abs_of_pos hb]
    _ ≤ ‖W - p - l‖ := Complex.abs_im_le_norm _

/-- No exterior point is congruent to a point of a deleted disk. -/
theorem notMem_lat_first {W u : ℂ} (hW : proj b hb W ∈ ext b hb) (hu : ‖u‖ ≤ 1 / 4) :
    W - (pt₁ b + eps b * u) ∉ (lat b hb).lattice := by
  intro h
  apply hW
  left
  refine ⟨u, by simpa using hu, ?_⟩
  rw [first_symm]
  exact (proj_eq_proj_iff b hb).mpr h

theorem notMem_lat_second {W u : ℂ} (hW : proj b hb W ∈ ext b hb) (hu : ‖u‖ ≤ 1 / 4) :
    W - (pt₂ b + eps b * u) ∉ (lat b hb).lattice := by
  intro h
  apply hW
  right
  refine ⟨u, by simpa using hu, ?_⟩
  rw [second_symm]
  exact (proj_eq_proj_iff b hb).mpr h

/-! ### Segment chains in the flat charts -/

theorem openAtlas_mem_target {i : Idx} {z : ℂ} (hz : z ∈ (baseChart b hb i).target)
    (hU : proj b hb (flat b i z) ∈ ext b hb) : z ∈ ((extAtlas b hb).chart i).target := by
  have hs : (baseChart b hb i).symm z ∈ (ext b hb : Set FlatTorus) := by
    rw [baseChart_symm]; exact hU
  have := (baseChart b hb i).map_subtype_source (s := ext b hb)
    (torusBase b hb).exterior_nonempty (x := ⟨_, hs⟩) ((baseChart b hb i).map_target hz)
  simpa [(baseChart b hb i).right_inv hz] using this

theorem extAtlas_symm_val (i : Idx) {z : ℂ} (hz : z ∈ ((extAtlas b hb).chart i).target) :
    (((extAtlas b hb).chart i).symm z : FlatTorus) = proj b hb (flat b i z) := by
  rw [← baseChart_symm]
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply (baseChart b hb i) _ hz

/-- Straight segment `t ↦ W + t D`. -/
def seg (W D : ℂ) (t : ℝ) : ℂ := W + (t : ℂ) * D

theorem seg_hasDerivAt (W D : ℂ) (t : ℝ) : HasDerivAt (seg W D) D t := by
  have := ((hasDerivAt_id t).ofReal_comp.mul_const D).const_add W
  unfold seg
  simpa using this

theorem seg_contDiff (W D : ℂ) : ContDiff ℝ 1 (seg W D) := by
  unfold seg
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- Hypotheses for a straight segment in flat chart `k` lying in the exterior. -/
def SegOK (k : Bool × Bool) (W D : ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, seg W D t ∈ (torusChart 0 b hb k).target ∧ proj b hb (seg W D t) ∈ ext b hb

/-- **A chain of straight segments in flat charts.** -/
def segChain (n : ℕ) (idx : Fin (n + 1) → Bool × Bool) (W D : Fin (n + 1) → ℂ)
    (hok : ∀ k, SegOK b hb (idx k) (W k) (D k))
    (hjoin : ∀ k : Fin n, proj b hb (W k.castSucc + D k.castSucc) = proj b hb (W k.succ)) :
    ChartChain (extAtlas b hb) n where
  index k := .inl (idx k)
  curve k := seg (W k) (D k)
  smooth k := seg_contDiff _ _
  mem k t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨h1, h2⟩ := hok k t ht
    refine openAtlas_mem_target b hb (i := .inl (idx k)) h1 ?_
    simpa [flat, chartShift, chartScale] using h2
  join k := by
    apply Subtype.ext
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have m1 := hok k.castSucc 1 h1
    have m0 := hok k.succ 0 h0
    rw [extAtlas_symm_val b hb (.inl (idx k.castSucc))
        (openAtlas_mem_target b hb (i := .inl _) m1.1 (by simpa [flat, chartShift, chartScale]
          using m1.2)),
      extAtlas_symm_val b hb (.inl (idx k.succ))
        (openAtlas_mem_target b hb (i := .inl _) m0.1 (by simpa [flat, chartShift, chartScale]
          using m0.2))]
    simpa [flat, chartShift, chartScale, seg] using hjoin k

theorem segChain_start (n : ℕ) (idx W D hok hjoin) :
    ((segChain b hb n idx W D hok hjoin).start : FlatTorus) = proj b hb (W 0) := by
  have m0 := hok 0 0 ⟨le_rfl, zero_le_one⟩
  change (((extAtlas b hb).chart (Sum.inl (idx 0) : Idx)).symm (seg (W 0) (D 0) 0) : FlatTorus) = _
  rw [extAtlas_symm_val b hb (.inl (idx 0))
    (openAtlas_mem_target b hb (i := .inl _) m0.1 (by simpa [flat, chartShift, chartScale]
      using m0.2))]
  simp [flat, chartShift, chartScale, seg]

theorem segChain_finish (n : ℕ) (idx W D hok hjoin) :
    ((segChain b hb n idx W D hok hjoin).finish : FlatTorus) =
      proj b hb (W (Fin.last n) + D (Fin.last n)) := by
  have m1 := hok (Fin.last n) 1 ⟨zero_le_one, le_rfl⟩
  change (((extAtlas b hb).chart (Sum.inl (idx (Fin.last n)) : Idx)).symm
    (seg (W (Fin.last n)) (D (Fin.last n)) 1) : FlatTorus) = _
  rw [extAtlas_symm_val b hb (.inl (idx (Fin.last n)))
    (openAtlas_mem_target b hb (i := .inl _) m1.1 (by simpa [flat, chartShift, chartScale]
      using m1.2))]
  simp [flat, chartShift, chartScale, seg]

/-- **Integral of a flat differential along a segment chain.** -/
theorem segChain_integral (n : ℕ) (idx W D hok hjoin) (f : ℂ → ℂ) (hhol hper) :
    (segChain b hb n idx W D hok hjoin).integral
        (flatDifferential b hb (torusBase b hb).exterior_nonempty f hhol hper) =
      ∑ k, ∫ t in (0 : ℝ)..1, D k * f (W k + (t : ℂ) * D k) := by
  unfold ChartChain.integral
  apply Finset.sum_congr rfl
  intro k _
  unfold period
  apply integral_congr
  intro t _
  change deriv (seg (W k) (D k)) t • coefficient
    (flatDifferential b hb (torusBase b hb).exterior_nonempty f hhol hper)
    (Sum.inl (idx k) : (extAtlas b hb).ι) (seg (W k) (D k) t) = _
  rw [(seg_hasDerivAt _ _ t).deriv, coefficient_flatDifferential, smul_eq_mul]
  simp [flat, chartShift, chartScale, seg]

/-! ### Change of variables on horizontal and vertical segments -/

theorem horizontal_integral (f : ℂ → ℂ) (x₀ y₀ d : ℝ) :
    (∫ t in (0 : ℝ)..1, (d : ℂ) * f ((x₀ + y₀ * I) + (t : ℂ) * d)) =
      ∫ x in x₀..x₀ + d, f (x + y₀ * I) := by
  have h := smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => f (x + y₀ * I))
    d x₀
  simp only [mul_zero, zero_add, mul_one] at h
  rw [add_comm d x₀] at h
  rw [← h, intervalIntegral.integral_const_mul, Complex.real_smul]
  congr 1
  apply integral_congr
  intro t _
  simp only
  congr 1
  push_cast
  ring

theorem vertical_integral (f : ℂ → ℂ) (x₀ y₀ d : ℝ) :
    (∫ t in (0 : ℝ)..1, ((d : ℂ) * I) * f ((x₀ + y₀ * I) + (t : ℂ) * (d * I))) =
      I * ∫ y in y₀..y₀ + d, f (x₀ + y * I) := by
  have h := smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := fun y : ℝ => f (x₀ + y * I))
    d y₀
  simp only [mul_zero, zero_add, mul_one] at h
  rw [add_comm d y₀] at h
  rw [← h, Complex.real_smul, intervalIntegral.integral_const_mul]
  rw [show ((d : ℂ) * I) * ∫ t in (0 : ℝ)..1, f ((x₀ + y₀ * I) + (t : ℂ) * (d * I)) =
    I * ((d : ℂ) * ∫ t in (0 : ℝ)..1, f ((x₀ + y₀ * I) + (t : ℂ) * (d * I))) by ring]
  congr 2
  apply integral_congr
  intro t _
  simp only
  congr 1
  push_cast
  ring

/-! ### Convenient exterior criteria -/

theorem mem_ext_of_re {W : ℂ} {δ₁ δ₂ : ℝ} (hδ₁ : eps b / 4 < δ₁) (hδ₂ : eps b / 4 < δ₂)
    (k₁ k₂ : ℤ) (h11 : k₁ + δ₁ ≤ W.re - 1 / 2) (h12 : W.re - 1 / 2 ≤ k₁ + 1 - δ₁)
    (h21 : k₂ + δ₂ ≤ W.re - 1) (h22 : W.re - 1 ≤ k₂ + 1 - δ₂) : proj b hb W ∈ ext b hb := by
  apply mem_exterior_of_far b hb
  · intro l hl
    exact hδ₁.trans_le (far_of_re b hb k₁ (by simpa using h11) (by simpa using h12) l hl)
  · intro l hl
    exact hδ₂.trans_le (far_of_re b hb k₂ (by simpa using h21) (by simpa using h22) l hl)

theorem mem_ext_of_im {W : ℂ} {δ : ℝ} (hδ : eps b / 4 < δ * b) (k : ℤ)
    (h1 : k * b + δ * b ≤ W.im - 3 * b / 4) (h2 : W.im - 3 * b / 4 ≤ k * b + b - δ * b) :
    proj b hb W ∈ ext b hb := by
  apply mem_exterior_of_far b hb
  · intro l hl
    exact hδ.trans_le (far_of_im b hb k (by simpa using h1) (by simpa using h2) l hl)
  · intro l hl
    exact hδ.trans_le (far_of_im b hb k (by simpa using h1) (by simpa using h2) l hl)

theorem mem_torusChart_target' {k : Bool × Bool} {z : ℂ} :
    z ∈ (torusChart 0 b hb k).target ↔
      (offset k.1 < z.re ∧ z.re < offset k.1 + 1) ∧ offset k.2 * b < z.im ∧
        z.im < (offset k.2 + 1) * b := by
  rw [mem_torusChart_target, lt_div_iff₀ hb, div_lt_iff₀ hb]

theorem seg_re (W D : ℂ) (t : ℝ) : (seg W D t).re = W.re + t * D.re := by simp [seg]
theorem seg_im (W D : ℂ) (t : ℝ) : (seg W D t).im = W.im + t * D.im := by simp [seg]

/-! ### The A-cycle -/

def aIdx : Fin 2 → Bool × Bool := ![(false, false), (true, false)]
def aW : Fin 2 → ℂ := ![((1 / 4 : ℝ) : ℂ) + ((b / 4 : ℝ) : ℂ) * I, ((3 / 4 : ℝ) : ℂ) + ((b / 4 : ℝ) : ℂ) * I]
def aD : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

theorem mem_ext_aLine {W : ℂ} (hW : W.im = b / 4) : proj b hb W ∈ ext b hb := by
  have he := eps_le_b b
  have hep := eps_pos b hb
  apply mem_ext_of_im b hb (δ := 1 / 4) (by nlinarith) (-1) <;> rw [hW] <;> push_cast <;> linarith

theorem aChain_ok (k : Fin 2) : SegOK b hb (aIdx k) (aW b k) (aD k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  refine ⟨?_, mem_ext_aLine b hb (by fin_cases k <;> simp [aW, aD, seg_im])⟩
  rw [mem_torusChart_target']
  fin_cases k <;> simp [aIdx, aW, aD, seg_re, seg_im, offset] <;> and_intros <;> nlinarith

/-- **The closed A-cycle** `Im W = b/4`, `Re W : 1/4 → 5/4`. -/
def aChain : ChartChain (extAtlas b hb) 1 :=
  segChain b hb 1 aIdx (aW b) aD (aChain_ok b hb) (by
    intro k
    fin_cases k
    simp only [aW, aD]
    congr 1
    simp
    push_cast
    ring)

theorem aChain_closed : (aChain b hb).finish = (aChain b hb).start := by
  apply Subtype.ext
  rw [aChain, segChain_finish, segChain_start]
  apply (proj_eq_proj_iff b hb).mpr
  refine mem_lat_of_re_im b hb (-1) 0 ?_ ?_ <;> simp [aW, aD] <;> norm_num

theorem continuousOn_line {f : ℂ → ℂ} (hf : ContinuousOn f {W | proj b hb W ∈ ext b hb})
    (g : ℝ → ℂ) (hg : Continuous g) (s : Set ℝ) (hs : ∀ x ∈ s, proj b hb (g x) ∈ ext b hb) :
    ContinuousOn (fun x => f (g x)) s :=
  hf.comp hg.continuousOn (fun x hx => hs x hx)

/-- **The A-period of a flat differential is the bottom-edge integral.** -/
theorem aChain_integral (f : ℂ → ℂ) (hhol hper) :
    (aChain b hb).integral (flatDifferential b hb (torusBase b hb).exterior_nonempty f hhol hper) =
      ∫ x in (1 / 4 : ℝ)..(5 / 4), f (x + ((b / 4 : ℝ) : ℂ) * I) := by
  have hc : ContinuousOn (fun x : ℝ => f (x + ((b / 4 : ℝ) : ℂ) * I)) (uIcc (1 / 4) (5 / 4)) :=
    continuousOn_line b hb hhol.continuousOn _ (by fun_prop) _ (fun x _ =>
      mem_ext_aLine b hb (by simp))
  rw [aChain, segChain_integral, Fin.sum_univ_two]
  simp only [aW, aD, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [horizontal_integral, horizontal_integral,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
  apply integral_add_adjacent_intervals
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl

/-! ### The B-cycle -/

def bIdx : Fin 2 → Bool × Bool := ![(false, false), (false, true)]
def bW : Fin 2 → ℂ := ![((1 / 4 : ℝ) : ℂ) + ((b / 4 : ℝ) : ℂ) * I, ((1 / 4 : ℝ) : ℂ) + ((3 * b / 4 : ℝ) : ℂ) * I]
def bD : Fin 2 → ℂ := ![((b / 2 : ℝ) : ℂ) * I, ((b / 2 : ℝ) : ℂ) * I]

theorem mem_ext_bLine {W : ℂ} (hW : W.re = 1 / 4) : proj b hb W ∈ ext b hb := by
  have he := eps_le_one b
  apply mem_ext_of_re b hb (δ₁ := 1 / 8) (δ₂ := 1 / 8) (by linarith) (by linarith) (-1) (-1) <;>
    rw [hW] <;> push_cast <;> linarith

theorem bChain_ok (k : Fin 2) : SegOK b hb (bIdx k) (bW b k) (bD b k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  refine ⟨?_, mem_ext_bLine b hb (by fin_cases k <;> simp [bW, bD, seg_re])⟩
  rw [mem_torusChart_target']
  fin_cases k <;> simp [bIdx, bW, bD, seg_re, seg_im, offset] <;> and_intros <;> nlinarith

/-- **The closed B-cycle** `Re W = 1/4`, `Im W : b/4 → 5b/4`. -/
def bChain : ChartChain (extAtlas b hb) 1 :=
  segChain b hb 1 bIdx (bW b) (bD b) (bChain_ok b hb) (by
    intro k
    fin_cases k
    simp only [bW, bD]
    congr 1
    simp
    push_cast
    ring)

theorem bChain_closed : (bChain b hb).finish = (bChain b hb).start := by
  apply Subtype.ext
  rw [bChain, segChain_finish, segChain_start]
  apply (proj_eq_proj_iff b hb).mpr
  refine mem_lat_of_re_im b hb 0 (-1) ?_ ?_ <;> simp [bW, bD] <;> ring

/-- **The B-period of a flat differential is the left-edge integral.** -/
theorem bChain_integral (f : ℂ → ℂ) (hhol hper) :
    (bChain b hb).integral (flatDifferential b hb (torusBase b hb).exterior_nonempty f hhol hper) =
      I * ∫ y in (b / 4 : ℝ)..(5 * b / 4), f (((1 / 4 : ℝ) : ℂ) + y * I) := by
  have hc : ContinuousOn (fun y : ℝ => f (((1 / 4 : ℝ) : ℂ) + y * I)) (uIcc (b / 4) (5 * b / 4)) :=
    continuousOn_line b hb hhol.continuousOn _ (by fun_prop) _ (fun x _ =>
      mem_ext_bLine b hb (by simp))
  rw [bChain, segChain_integral, Fin.sum_univ_two]
  simp only [bW, bD, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [vertical_integral, vertical_integral, ← mul_add]
  congr 1
  rw [show b / 4 + b / 2 = 3 * b / 4 by ring, show 3 * b / 4 + b / 2 = 5 * b / 4 by ring]
  apply integral_add_adjacent_intervals
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl

/-! ### The crossing arc -/

variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

def cIdx : Fin 3 → Bool × Bool := ![(true, true), (true, true), (true, true)]
def cW : Fin 3 → ℂ := ![pt₂ b + eps b * r, pt₂ b + eps b * r + eps b * I,
  pt₁ b + eps b * r + eps b * I]
def cD : Fin 3 → ℂ := ![eps b * I, -(1 / 2), -(eps b * I)]

include hb hr hr1 in
theorem cChain_ok (k : Fin 3) : SegOK b hb (cIdx k) (cW b r k) (cD b k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  have he := eps_le_one b
  have he' := eps_le_b b
  have hep := eps_pos b hb
  have her : eps b / 4 < eps b * r := by nlinarith
  have her1 : eps b * r < eps b := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [mem_torusChart_target']
    fin_cases k <;> simp [cIdx, cW, cD, seg_re, seg_im, offset] <;> and_intros <;> nlinarith
  · fin_cases k
    · apply mem_ext_of_re b hb (δ₁ := 1 / 4) (δ₂ := eps b * r) (by linarith) her 0 0 <;>
        simp [cW, cD, seg_re] <;> nlinarith
    · apply mem_ext_of_im b hb (δ := eps b / (2 * b)) (by field_simp; linarith) 0 <;>
        simp [cW, cD, seg_im] <;> field_simp <;> nlinarith
    · apply mem_ext_of_re b hb (δ₁ := eps b * r) (δ₂ := 1 / 4) her (by linarith) 0 (-1) <;>
        simp [cW, cD, seg_re] <;> nlinarith

/-- The crossing chain from `p₂ + εr` to `p₁ + εr` (up, across, down). -/
def cChain : ChartChain (extAtlas b hb) 2 :=
  segChain b hb 2 cIdx (cW b r) (cD b) (cChain_ok b hb r hr hr1) (by
    intro k
    fin_cases k
    · simp [cW, cD]
    · simp only [cW, cD]
      congr 1
      simp [pt₁, pt₂]
      ring)

/-- **The crossing arc** of the flat base. -/
def crossingArc : CrossingArc (torusBase b hb) (torusBaseAtlas b hb) r hr hr1 where
  n := 2
  chain := cChain b hb r hr hr1
  start_eq := by
    apply Subtype.ext
    rw [cChain, segChain_start]
    change _ = (torusBase b hb).second.symm r
    rw [second_symm]
    simp [cW]
  finish_eq := by
    apply Subtype.ext
    rw [cChain, segChain_finish]
    change _ = (torusBase b hb).first.symm r
    rw [first_symm]
    simp [cW, cD]

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
