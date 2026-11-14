module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaSlitPrim

/-!
# Green's theorem on the exterior region cut along `im W = 3/4`

* `pw c Φ₁ Φ₂`: `Φ₁` on `im ≤ c`, `Φ₂` above; `rectBdry_split_mid`: the boundary integrals of
  the two halves of a rectangle cut at `im = c` add up to the boundary integral of `pw` plus the
  line term `∫ (Φ₂ − Φ₁)(x + ci) dx`.
* `cutF U Ψ`: `Ψ` cut off near the two holes (bumps `cB1`, `cB2`) and extended by zero;
* **`exterior_green_slit`**: for slit primitives `Fl` on `UL`, `Fu` on `UU`,
  `rectBdry (pw) outer − rectBdry (pw) square₁ − rectBdry (pw) square₂ + conj kB ∫_{between} f
     + conj kC ∫_{right} f = 2i ∫_{ERc} conj(ω.f) η.f`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### Cutting a rectangle along a horizontal line -/

/-- `Φ₁` below the line `im = c` (inclusive), `Φ₂` above. -/
def pw (c : ℝ) (Φ₁ Φ₂ : ℂ → ℂ) (W : ℂ) : ℂ := if W.im ≤ c then Φ₁ W else Φ₂ W

theorem mem_rect_of {x₀ x₁ y₀ y₁ x y : ℝ} (hx : x ∈ Icc x₀ x₁) (hy : y ∈ Icc y₀ y₁) :
    (x : ℂ) + y * I ∈ Icc x₀ x₁ ×ℂ Icc y₀ y₁ := by
  rw [mem_reProdIm]; simpa using ⟨hx, hy⟩

theorem im_add_mul_I (x y : ℝ) : ((x : ℂ) + y * I).im = y := by simp

/-- **Cutting a rectangle along `im = c`.** -/
theorem rectBdry_split_mid {Φ₁ Φ₂ : ℂ → ℂ} {x₀ x₁ y₀ c y₁ : ℝ} (hx : x₀ ≤ x₁) (h0 : y₀ ≤ c)
    (h1 : c < y₁) (hc1 : ContinuousOn Φ₁ (Icc x₀ x₁ ×ℂ Icc y₀ c))
    (hc2 : ContinuousOn Φ₂ (Icc x₀ x₁ ×ℂ Icc c y₁)) :
    rectBdry Φ₁ x₀ x₁ y₀ c + rectBdry Φ₂ x₀ x₁ c y₁ =
      rectBdry (pw c Φ₁ Φ₂) x₀ x₁ y₀ y₁ + ∫ x : ℝ in x₀..x₁, (Φ₂ (x + c * I) - Φ₁ (x + c * I)) := by
  have hor : ∀ {Φ : ℂ → ℂ} {a b : ℝ} (y : ℝ), y ∈ Icc a b → ContinuousOn Φ (Icc x₀ x₁ ×ℂ Icc a b) →
      IntervalIntegrable (fun x : ℝ => Φ (x + y * I)) volume x₀ x₁ := fun y hy hΦ =>
    (continuousOn_horiz hΦ fun x hx' => mem_rect_of (by rw [uIcc_of_le hx] at hx'; exact hx')
      hy).intervalIntegrable
  have ver : ∀ {Φ : ℂ → ℂ} {a b : ℝ} (x : ℝ), a ≤ b → x ∈ Icc x₀ x₁ →
      ContinuousOn Φ (Icc x₀ x₁ ×ℂ Icc a b) →
      IntervalIntegrable (fun y : ℝ => Φ (x + y * I)) volume a b := fun x hab hx hΦ =>
    (continuousOn_vert hΦ fun y hy => mem_rect_of hx (by rwa [uIcc_of_le hab] at hy)).intervalIntegrable
  have hx0 : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hx⟩
  have hx1 : x₁ ∈ Icc x₀ x₁ := ⟨hx, le_rfl⟩
  have vsplit : ∀ x ∈ Icc x₀ x₁, (∫ y : ℝ in y₀..y₁, pw c Φ₁ Φ₂ (x + y * I)) =
      (∫ y : ℝ in y₀..c, Φ₁ (x + y * I)) + ∫ y : ℝ in c..y₁, Φ₂ (x + y * I) := by
    intro x hx'
    have e1 : (∫ y : ℝ in y₀..c, pw c Φ₁ Φ₂ (x + y * I)) = ∫ y : ℝ in y₀..c, Φ₁ (x + y * I) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le h0] at hy
      simp only [pw, im_add_mul_I, if_pos hy.2]
    have e2 : (∫ y : ℝ in c..y₁, pw c Φ₁ Φ₂ (x + y * I)) = ∫ y : ℝ in c..y₁, Φ₂ (x + y * I) := by
      refine integral_congr_ae (ae_of_all _ fun y hy => ?_)
      rw [uIoc_of_le h1.le] at hy
      simp only [pw, im_add_mul_I, if_neg (not_le.mpr hy.1)]
    have i1 : IntervalIntegrable (fun y : ℝ => pw c Φ₁ Φ₂ (x + y * I)) volume y₀ c :=
      (ver x h0 hx' hc1).congr (fun y hy => by
        rw [uIoc_of_le h0] at hy
        simp only [pw, im_add_mul_I, if_pos hy.2])
    have i2 : IntervalIntegrable (fun y : ℝ => pw c Φ₁ Φ₂ (x + y * I)) volume c y₁ :=
      (ver x h1.le hx' hc2).congr (fun y hy => by
        rw [uIoc_of_le h1.le] at hy
        simp only [pw, im_add_mul_I, if_neg (not_le.mpr hy.1)])
    rw [← integral_add_adjacent_intervals i1 i2, e1, e2]
  have hb : (∫ x : ℝ in x₀..x₁, pw c Φ₁ Φ₂ (x + y₀ * I)) = ∫ x : ℝ in x₀..x₁, Φ₁ (x + y₀ * I) :=
    integral_congr fun x _ => by simp only [pw, im_add_mul_I, if_pos h0]
  have ht : (∫ x : ℝ in x₀..x₁, pw c Φ₁ Φ₂ (x + y₁ * I)) = ∫ x : ℝ in x₀..x₁, Φ₂ (x + y₁ * I) :=
    integral_congr fun x _ => by simp only [pw, im_add_mul_I, if_neg (not_le.mpr h1)]
  unfold rectBdry
  rw [hb, ht, vsplit x₀ hx0, vsplit x₁ hx1,
    integral_sub (hor c ⟨le_rfl, h1.le⟩ hc2) (hor c ⟨h0, le_rfl⟩ hc1)]
  ring

/-! ### The cut-off near the holes -/

/-- The bump at the first hole (`= 1` on `|W - p₁| ≤ 57/2500`, `= 0` beyond `117/5000`). -/
def cB1 : ContDiffBump Pt1 := ⟨57 / 2500, 117 / 5000, by norm_num, by norm_num⟩
/-- The bump at the second hole. -/
def cB2 : ContDiffBump Pt2 := ⟨57 / 2500, 117 / 5000, by norm_num, by norm_num⟩

/-- The two small balls on which the cut-off vanishes. -/
abbrev Balls : Set ℂ := ball Pt1 (57 / 2500) ∪ ball Pt2 (57 / 2500)

open scoped Classical in
/-- `Ψ` cut off near the two holes and extended by zero off `U`. -/
def cutF (U : Set ℂ) (Ψ : ℂ → ℂ) (W : ℂ) : ℂ :=
  if W ∈ U then ((1 - cB1 W - cB2 W : ℝ) : ℂ) * Ψ W else 0

theorem cutC_eq_zero {W : ℂ} (h : W ∈ Balls) : 1 - cB1 W - cB2 W = 0 := by
  rcases h with h | h
  · have hn : ‖W - Pt1‖ ≤ 1 / 16 := by rw [mem_ball, dist_eq_norm] at h; linarith
    rw [cB1.one_of_mem_closedBall (ball_subset_closedBall h),
      cB2.zero_of_le_dist (le_trans (by norm_num [cB2]) (dist_Pt2_of_near_Pt1 hn))]
    ring
  · have hn : ‖W - Pt2‖ ≤ 1 / 16 := by rw [mem_ball, dist_eq_norm] at h; linarith
    rw [cB2.one_of_mem_closedBall (ball_subset_closedBall h),
      cB1.zero_of_le_dist (le_trans (by norm_num [cB1]) (dist_Pt1_of_near_Pt2 hn))]
    ring

theorem cutF_eq_zero {U : Set ℂ} {Ψ : ℂ → ℂ} {W : ℂ} (h : W ∈ Balls) : cutF U Ψ W = 0 := by
  unfold cutF
  split_ifs
  · rw [cutC_eq_zero h]; simp
  · rfl

theorem cutF_eq_of_far {U : Set ℂ} {Ψ : ℂ → ℂ} {W : ℂ} (hW : W ∈ U) (h1 : 117 / 5000 ≤ dist W Pt1)
    (h2 : 117 / 5000 ≤ dist W Pt2) : cutF U Ψ W = Ψ W := by
  unfold cutF
  rw [if_pos hW, cB1.zero_of_le_dist (by simpa [cB1] using h1),
    cB2.zero_of_le_dist (by simpa [cB2] using h2)]
  simp

theorem contDiff_cutC : ContDiff ℝ 1 (fun W : ℂ => ((1 - cB1 W - cB2 W : ℝ) : ℂ)) :=
  ofRealCLM.contDiff.comp ((contDiff_const.sub cB1.contDiff).sub cB2.contDiff)

theorem contDiffOn_cutF {U : Set ℂ} (hU : IsOpen U) {Ψ : ℂ → ℂ} (hΨ : ContDiffOn ℝ 1 Ψ U) :
    ContDiffOn ℝ 1 (cutF U Ψ) (U ∪ Balls) := by
  intro W hW
  apply ContDiffAt.contDiffWithinAt
  by_cases hU' : W ∈ U
  · have he : cutF U Ψ =ᶠ[𝓝 W] fun W => ((1 - cB1 W - cB2 W : ℝ) : ℂ) * Ψ W := by
      filter_upwards [hU.mem_nhds hU'] with W' hW'
      rw [cutF, if_pos hW']
    exact (contDiff_cutC.contDiffAt.mul ((hΨ W hU').contDiffAt (hU.mem_nhds hU'))).congr_of_eventuallyEq he
  · have hb : W ∈ Balls := hW.resolve_left hU'
    have he : cutF U Ψ =ᶠ[𝓝 W] fun _ => 0 := by
      filter_upwards [(isOpen_ball.union isOpen_ball).mem_nhds hb] with W' hW'
      exact cutF_eq_zero hW'
    exact contDiffAt_const.congr_of_eventuallyEq he

/-! ### Covering the two closed halves -/

theorem norm_lt_of_sq {W p : ℂ} {a b r : ℝ} (ha : |W.re - p.re| ≤ a) (hb : |W.im - p.im| ≤ b)
    (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 < r ^ 2) : ‖W - p‖ < r := by
  have h1 : ‖W - p‖ ^ 2 = (W.re - p.re) ^ 2 + (W.im - p.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : (W.re - p.re) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h3 : (W.im - p.im) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have : ‖W - p‖ ^ 2 < r ^ 2 := by rw [h1]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hr this

/-- The closed lower half of the fundamental rectangle. -/
abbrev RLo : Set ℂ := Icc (1 / 4 : ℝ) (5 / 4) ×ℂ Icc (1 / 4 : ℝ) (3 / 4)
/-- The closed upper half of the fundamental rectangle. -/
abbrev RUp : Set ℂ := Icc (1 / 4 : ℝ) (5 / 4) ×ℂ Icc (3 / 4 : ℝ) (5 / 4)

theorem strip_cover (W : ℂ) :
    (W.re < 1 / 2 - 1 / 63) ∨ (1 / 2 + 1 / 63 < W.re ∧ W.re < 1 - 1 / 63) ∨ (1 + 1 / 63 < W.re) ∨
      |W.re - Pt1.re| ≤ 1 / 63 ∨ |W.re - Pt2.re| ≤ 1 / 63 := by
  simp only [Pt1_re, Pt2_re]
  by_cases a : W.re < 1 / 2 - 1 / 63
  · exact Or.inl a
  by_cases b : 1 / 2 + 1 / 63 < W.re ∧ W.re < 1 - 1 / 63
  · exact Or.inr (Or.inl b)
  by_cases c : 1 + 1 / 63 < W.re
  · exact Or.inr (Or.inr (Or.inl c))
  push_neg at a b c
  by_cases d : W.re ≤ 1 / 2 + 1 / 63
  · right; right; right; left; rw [abs_le]; constructor <;> linarith
  · right; right; right; right; rw [abs_le]; push_neg at d
    have := b d; constructor <;> linarith

theorem RLo_subset : RLo ⊆ UL ∪ Balls := by
  intro W hW
  rw [mem_reProdIm, mem_Icc, mem_Icc] at hW
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hW
  by_cases hb : W.im < 3 / 4 - 1 / 63
  · exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [mem_orect]; exact ⟨by linarith, by linarith,
      by linarith, hb⟩))))
  push_neg at hb
  rcases strip_cover W with a | b | c | d | e
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [mem_orect]; exact ⟨by linarith, a,
      by linarith, by linarith⟩))))
  · exact Or.inl (Or.inl (Or.inr (by rw [mem_orect]; exact ⟨b.1, b.2, by linarith, by linarith⟩)))
  · exact Or.inl (Or.inr (by rw [mem_orect]; exact ⟨c, by linarith, by linarith, by linarith⟩))
  · refine Or.inr (Or.inl ?_)
    rw [mem_ball, dist_eq_norm]
    exact norm_lt_of_sq d (b := 1 / 63) (by rw [abs_le]; simp; constructor <;> linarith)
      (by norm_num) (by norm_num)
  · refine Or.inr (Or.inr ?_)
    rw [mem_ball, dist_eq_norm]
    exact norm_lt_of_sq e (b := 1 / 63) (by rw [abs_le]; simp; constructor <;> linarith)
      (by norm_num) (by norm_num)

theorem RUp_subset : RUp ⊆ UU ∪ Balls := by
  intro W hW
  rw [mem_reProdIm, mem_Icc, mem_Icc] at hW
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hW
  by_cases hb : 3 / 4 + 1 / 63 < W.im
  · exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [mem_orect]; exact ⟨by linarith, by linarith,
      hb, by linarith⟩))))
  push_neg at hb
  rcases strip_cover W with a | b | c | d | e
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [mem_orect]; exact ⟨by linarith, a,
      by linarith, by linarith⟩))))
  · exact Or.inl (Or.inl (Or.inr (by rw [mem_orect]; exact ⟨b.1, b.2, by linarith, by linarith⟩)))
  · exact Or.inl (Or.inr (by rw [mem_orect]; exact ⟨c, by linarith, by linarith, by linarith⟩))
  · refine Or.inr (Or.inl ?_)
    rw [mem_ball, dist_eq_norm]
    exact norm_lt_of_sq d (b := 1 / 63) (by rw [abs_le]; simp; constructor <;> linarith)
      (by norm_num) (by norm_num)
  · refine Or.inr (Or.inr ?_)
    rw [mem_ball, dist_eq_norm]
    exact norm_lt_of_sq e (b := 1 / 63) (by rw [abs_le]; simp; constructor <;> linarith)
      (by norm_num) (by norm_num)

/-! ### Green on the cut exterior -/

section Ext

variable {τ : ℂ} (ω η : PlanarForm τ) {Fl Fu : ℂ → ℂ} {kB kC : ℂ}
  (hFl : ∀ W ∈ UL, HasDerivAt Fl (ω.f W) W) (hFu : ∀ W ∈ UU, HasDerivAt Fu (ω.f W) W)
  (hA : ∀ W ∈ LeftL ∩ LeftU, Fu W = Fl W) (hB : ∀ W ∈ MidL ∩ MidU, Fu W = Fl W + kB)
  (hC : ∀ W ∈ RightL ∩ RightU, Fu W = Fl W + kC)

/-- The lower part of the exterior region. -/
abbrev ERl : Set ℂ := RLo \ (cSq1 ∪ cSq2)
/-- The upper part of the exterior region. -/
abbrev ERu : Set ℂ := RUp \ (cSq1 ∪ cSq2)

theorem far_of_not_cSq {W : ℂ} (h : W ∉ cSq1 ∪ cSq2) :
    117 / 5000 < dist W Pt1 ∧ 117 / 5000 < dist W Pt2 := by
  have h1 := lt_norm_of_not_cSq1 fun h' => h (Or.inl h')
  have h2 := lt_norm_of_not_cSq2 fun h' => h (Or.inr h')
  rw [dist_eq_norm, dist_eq_norm]
  constructor <;> linarith

theorem not_Balls_of_far {W : ℂ} (h : 117 / 5000 < dist W Pt1 ∧ 117 / 5000 < dist W Pt2) :
    W ∉ Balls := by
  rintro (h' | h') <;> rw [mem_ball] at h' <;> linarith [h.1, h.2]

/-- Green on one closed half with its own primitive. -/
theorem half_area {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ Dom)
    (hF : ∀ W ∈ U, HasDerivAt F (ω.f W) W) {R : Set ℂ} (hR : R ⊆ U ∪ Balls) :
    ∀ x₀ x₁ y₀ y₁ : ℝ, x₀ ≤ x₁ → y₀ ≤ y₁ → Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ R →
      rectBdry (cutF U (fun W => conj (F W) * η.f W)) x₀ x₁ y₀ y₁ =
        ∫ z in Icc x₀ x₁ ×ℂ Icc y₀ y₁, lam (fderiv ℝ (cutF U (fun W => conj (F W) * η.f W)) z) := by
  intro x₀ x₁ y₀ y₁ hx hy hsub
  have hFd : DifferentiableOn ℂ F U := fun W hW => (hF W hW).differentiableAt.differentiableWithinAt
  have hΨ := contDiffOn_conj_mul hU hFd (η.hf.mono hUD)
  exact rectBdry_eq_area (hU.union (isOpen_ball.union isOpen_ball)) (contDiffOn_cutF hU hΨ) hx hy
    (hsub.trans hR)

end Ext

theorem volume_im_line (c : ℝ) : volume {z : ℂ | z.im = c} = 0 := by
  have e : {z : ℂ | z.im = c} = measurableEquivRealProd ⁻¹' (univ ×ˢ {c}) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e, (volume_preserving_equiv_real_prod).measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

section ExtMain

variable {τ : ℂ} (ω η : PlanarForm τ) {Fl Fu : ℂ → ℂ} {kB kC : ℂ}
  (hFl : ∀ W ∈ UL, HasDerivAt Fl (ω.f W) W) (hFu : ∀ W ∈ UU, HasDerivAt Fu (ω.f W) W)
  (hA : ∀ W ∈ LeftL ∩ LeftU, Fu W = Fl W) (hB : ∀ W ∈ MidL ∩ MidU, Fu W = Fl W + kB)
  (hC : ∀ W ∈ RightL ∩ RightU, Fu W = Fl W + kC)

/-- The far part of the closed fundamental rectangle. -/
def farR : Set ℂ := {W | W ∈ fRect ∧ 117 / 5000 < dist W Pt1 ∧ 117 / 5000 < dist W Pt2}

theorem bdryIn_outer_farR : BdryIn farR (1 / 4) (5 / 4) (1 / 4) (5 / 4) := by
  rw [BdryIn, uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 5 / 4)]
  have hd : ∀ (W : ℂ), W ∈ fRect → (W.im = 1 / 4 ∨ W.im = 5 / 4 ∨ W.re = 1 / 4 ∨ W.re = 5 / 4) →
      W ∈ farR := by
    intro W hW h
    refine ⟨hW, ?_, ?_⟩ <;> rcases h with h | h | h | h <;>
      first
      | exact lt_of_lt_of_le (by norm_num) (le_dist_of_im (r := 1 / 4) (by
          rw [h]; simp only [Pt1_im, Pt2_im]; norm_num [abs_of_pos, abs_of_neg]))
      | exact lt_of_lt_of_le (by norm_num) (le_dist_of_re (r := 1 / 4) (by
          rw [h]; simp only [Pt1_re, Pt2_re]; norm_num [abs_of_pos, abs_of_neg]))
  refine ⟨fun x hx => ⟨hd _ (mem_rect_of hx ⟨le_rfl, by norm_num⟩) (Or.inl (by simp)),
    hd _ (mem_rect_of hx ⟨by norm_num, le_rfl⟩) (Or.inr (Or.inl (by simp)))⟩,
    fun y hy => ⟨hd _ (mem_rect_of ⟨le_rfl, by norm_num⟩ hy) (Or.inr (Or.inr (Or.inl (by simp)))),
      hd _ (mem_rect_of ⟨by norm_num, le_rfl⟩ hy) (Or.inr (Or.inr (Or.inr (by simp))))⟩⟩

theorem bdryIn_sq1_farR : BdryIn farR (122 / 256) (134 / 256) (186 / 256) (198 / 256) := by
  have h := bdryIn_sq_gen (K := farR) (p := Pt1) (a := 6 / 256) (by norm_num) (by
    intro W hW hn
    rw [← cSq1_eq] at hW
    refine ⟨cSq1_subset_fRect hW, ?_, ?_⟩
    · rw [dist_eq_norm]; linarith
    · exact lt_of_lt_of_le (by norm_num) (dist_Pt2_of_near_Pt1 (by linarith [norm_le_of_cSq1 hW])))
  simp only [Pt1_re, Pt1_im] at h
  norm_num at h ⊢
  exact h

theorem bdryIn_sq2_farR : BdryIn farR (250 / 256) (262 / 256) (186 / 256) (198 / 256) := by
  have h := bdryIn_sq_gen (K := farR) (p := Pt2) (a := 6 / 256) (by norm_num) (by
    intro W hW hn
    rw [← cSq2_eq] at hW
    refine ⟨cSq2_subset_fRect hW, ?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num) (dist_Pt1_of_near_Pt2 (by linarith [norm_le_of_cSq2 hW]))
    · rw [dist_eq_norm]; linarith)
  simp only [Pt2_re, Pt2_im] at h
  norm_num at h ⊢
  exact h

theorem pw_cut_eq {Ψl Ψu : ℂ → ℂ} {W : ℂ} (hW : W ∈ farR) :
    pw (3 / 4) (cutF UL Ψl) (cutF UU Ψu) W = pw (3 / 4) Ψl Ψu W := by
  obtain ⟨hR, h1, h2⟩ := hW
  rw [mem_fRect] at hR
  have hnb : W ∉ Balls := not_Balls_of_far ⟨h1, h2⟩
  unfold pw
  split_ifs with h
  · have hm : W ∈ RLo := by rw [mem_reProdIm]; exact ⟨⟨hR.1.1, hR.1.2⟩, ⟨hR.2.1, h⟩⟩
    exact cutF_eq_of_far ((RLo_subset hm).resolve_right hnb) h1.le h2.le
  · have hm : W ∈ RUp := by
      rw [mem_reProdIm]; exact ⟨⟨hR.1.1, hR.1.2⟩, ⟨by push_neg at h; exact h.le, hR.2.2⟩⟩
    exact cutF_eq_of_far ((RUp_subset hm).resolve_right hnb) h1.le h2.le

include hFl hFu hA hB hC in
/-- **Green's theorem on the exterior region, cut along `im W = 3/4`.** -/
theorem exterior_green_slit :
    rectBdry (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
        (1 / 4) (5 / 4) (1 / 4) (5 / 4) -
      rectBdry (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
        (122 / 256) (134 / 256) (186 / 256) (198 / 256) -
      rectBdry (pw (3 / 4) (fun W => conj (Fl W) * η.f W) (fun W => conj (Fu W) * η.f W))
        (250 / 256) (262 / 256) (186 / 256) (198 / 256) +
      conj kB * (∫ x : ℝ in (134 / 256 : ℝ)..(250 / 256), η.f (x + (3 / 4 : ℝ) * I)) +
      conj kC * (∫ x : ℝ in (262 / 256 : ℝ)..(5 / 4), η.f (x + (3 / 4 : ℝ) * I)) =
      2 * I * ∫ W in ERc, conj (ω.f W) * η.f W := by
  set Ψl : ℂ → ℂ := fun W => conj (Fl W) * η.f W with hΨl
  set Ψu : ℂ → ℂ := fun W => conj (Fu W) * η.f W with hΨu
  set Tl := cutF UL Ψl
  set Tu := cutF UU Ψu
  have hFld : DifferentiableOn ℂ Fl UL := fun W hW => (hFl W hW).differentiableAt.differentiableWithinAt
  have hFud : DifferentiableOn ℂ Fu UU := fun W hW => (hFu W hW).differentiableAt.differentiableWithinAt
  have hsl : ContDiffOn ℝ 1 Tl (UL ∪ Balls) :=
    contDiffOn_cutF isOpen_UL (contDiffOn_conj_mul isOpen_UL hFld (η.hf.mono UL_Dom))
  have hsu : ContDiffOn ℝ 1 Tu (UU ∪ Balls) :=
    contDiffOn_cutF isOpen_UU (contDiffOn_conj_mul isOpen_UU hFud (η.hf.mono UU_Dom))
  have oL : IsOpen (UL ∪ Balls) := isOpen_UL.union (isOpen_ball.union isOpen_ball)
  have oU : IsOpen (UU ∪ Balls) := isOpen_UU.union (isOpen_ball.union isOpen_ball)
  -- the six Green identities
  have s1L : Icc (122 / 256 : ℝ) (134 / 256) ×ℂ Icc (186 / 256 : ℝ) (3 / 4) ⊆ RLo := by
    intro W hW; rw [mem_reProdIm] at hW ⊢
    exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], hW.2.2⟩⟩
  have s2L : Icc (250 / 256 : ℝ) (262 / 256) ×ℂ Icc (186 / 256 : ℝ) (3 / 4) ⊆ RLo := by
    intro W hW; rw [mem_reProdIm] at hW ⊢
    exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], hW.2.2⟩⟩
  have s1U : Icc (122 / 256 : ℝ) (134 / 256) ×ℂ Icc (3 / 4 : ℝ) (198 / 256) ⊆ RUp := by
    intro W hW; rw [mem_reProdIm] at hW ⊢
    exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨hW.2.1, by linarith [hW.2.2]⟩⟩
  have s2U : Icc (250 / 256 : ℝ) (262 / 256) ×ℂ Icc (3 / 4 : ℝ) (198 / 256) ⊆ RUp := by
    intro W hW; rw [mem_reProdIm] at hW ⊢
    exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨hW.2.1, by linarith [hW.2.2]⟩⟩
  have gRL := rectBdry_eq_area oL hsl (by norm_num) (by norm_num) RLo_subset
  have gRU := rectBdry_eq_area oU hsu (by norm_num) (by norm_num) RUp_subset
  have g1L := rectBdry_eq_area oL hsl (by norm_num) (by norm_num) (s1L.trans RLo_subset)
  have g2L := rectBdry_eq_area oL hsl (by norm_num) (by norm_num) (s2L.trans RLo_subset)
  have g1U := rectBdry_eq_area oU hsu (by norm_num) (by norm_num) (s1U.trans RUp_subset)
  have g2U := rectBdry_eq_area oU hsu (by norm_num) (by norm_num) (s2U.trans RUp_subset)
  -- splitting along the line
  have cL : ContinuousOn Tl RLo := hsl.continuousOn.mono RLo_subset
  have cU : ContinuousOn Tu RUp := hsu.continuousOn.mono RUp_subset
  have spR := rectBdry_split_mid (Φ₁ := Tl) (Φ₂ := Tu) (x₀ := 1 / 4) (x₁ := 5 / 4) (y₀ := 1 / 4)
    (c := 3 / 4) (y₁ := 5 / 4) (by norm_num) (by norm_num) (by norm_num) cL cU
  have sp1 := rectBdry_split_mid (Φ₁ := Tl) (Φ₂ := Tu) (x₀ := 122 / 256) (x₁ := 134 / 256)
    (y₀ := 186 / 256) (c := 3 / 4) (y₁ := 198 / 256) (by norm_num) (by norm_num) (by norm_num)
    (cL.mono s1L) (cU.mono s1U)
  have sp2 := rectBdry_split_mid (Φ₁ := Tl) (Φ₂ := Tu) (x₀ := 250 / 256) (x₁ := 262 / 256)
    (y₀ := 186 / 256) (c := 3 / 4) (y₁ := 198 / 256) (by norm_num) (by norm_num) (by norm_num)
    (cL.mono s2L) (cU.mono s2U)
  rw [rectBdry_congr bdryIn_outer_farR (fun W hW => pw_cut_eq hW)] at spR
  rw [rectBdry_congr bdryIn_sq1_farR (fun W hW => pw_cut_eq hW)] at sp1
  rw [rectBdry_congr bdryIn_sq2_farR (fun W hW => pw_cut_eq hW)] at sp2
  -- the line integrals
  set D : ℝ → ℂ := fun x => Tu (x + (3 / 4 : ℝ) * I) - Tl (x + (3 / 4 : ℝ) * I) with hD
  have hDc : ContinuousOn D (Icc (1 / 4) (5 / 4)) := by
    refine (continuousOn_horiz cU fun x hx => mem_rect_of hx ⟨by norm_num, by norm_num⟩).sub
      (continuousOn_horiz cL fun x hx => mem_rect_of hx ⟨by norm_num, le_rfl⟩)
  have iD : ∀ a b : ℝ, a ∈ Icc (1 / 4 : ℝ) (5 / 4) → b ∈ Icc (1 / 4 : ℝ) (5 / 4) →
      IntervalIntegrable D volume a b := fun a b ha hb =>
    (hDc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have line : (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), D x) =
      (∫ x : ℝ in (1 / 4 : ℝ)..(122 / 256), D x) + (∫ x : ℝ in (122 / 256 : ℝ)..(134 / 256), D x) +
        (∫ x : ℝ in (134 / 256 : ℝ)..(250 / 256), D x) +
        (∫ x : ℝ in (250 / 256 : ℝ)..(262 / 256), D x) + ∫ x : ℝ in (262 / 256 : ℝ)..(5 / 4), D x := by
    have m : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 5 / 4 → t ∈ Icc (1 / 4 : ℝ) (5 / 4) := fun t a b => ⟨a, b⟩
    rw [integral_add_adjacent_intervals (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num)) ) (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))),
      integral_add_adjacent_intervals (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))) (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))),
      integral_add_adjacent_intervals (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))) (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))),
      integral_add_adjacent_intervals (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num))) (iD _ _ (m _ (by norm_num) (by norm_num))
        (m _ (by norm_num) (by norm_num)))]
  have farLine : ∀ x : ℝ, (x ≤ 122 / 256 ∨ (134 / 256 ≤ x ∧ x ≤ 250 / 256) ∨ 262 / 256 ≤ x) →
      117 / 5000 < dist ((x : ℂ) + (3 / 4 : ℝ) * I) Pt1 ∧
        117 / 5000 < dist ((x : ℂ) + (3 / 4 : ℝ) * I) Pt2 := by
    intro x hx
    constructor <;> refine lt_of_lt_of_le (by norm_num) (le_dist_of_re (r := 6 / 256) ?_)
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        Pt1_re]
      rcases hx with h | ⟨h, -⟩ | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        Pt2_re]
      rcases hx with h | ⟨-, h⟩ | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  have lineM : ∀ {a b c d : ℝ} (x : ℝ), a < x → x < b → c < 3 / 4 → 3 / 4 < d →
      (x : ℂ) + (3 / 4 : ℝ) * I ∈ orect a b c d := fun x h1 h2 h3 h4 => by
    rw [mem_orect]; simpa using ⟨h1, h2, h3, h4⟩
  have DA : ∀ x ∈ uIcc (1 / 4 : ℝ) (122 / 256), D x = 0 := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hm : (x : ℂ) + (3 / 4 : ℝ) * I ∈ LeftL ∩ LeftU :=
      ⟨lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num),
        lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num)⟩
    have hf := farLine x (Or.inl hx.2)
    show cutF UU Ψu _ - cutF UL Ψl _ = _
    rw [cutF_eq_of_far (Or.inl (Or.inl (Or.inr hm.2))) hf.1.le hf.2.le,
      cutF_eq_of_far (Or.inl (Or.inl (Or.inr hm.1))) hf.1.le hf.2.le]
    simp only [hΨl, hΨu, hA _ hm, sub_self]
  have DB : ∀ x ∈ uIcc (134 / 256 : ℝ) (250 / 256), D x = conj kB * η.f (x + (3 / 4 : ℝ) * I) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hm : (x : ℂ) + (3 / 4 : ℝ) * I ∈ MidL ∩ MidU :=
      ⟨lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num),
        lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num)⟩
    have hf := farLine x (Or.inr (Or.inl hx))
    show cutF UU Ψu _ - cutF UL Ψl _ = _
    rw [cutF_eq_of_far (Or.inl (Or.inr hm.2)) hf.1.le hf.2.le,
      cutF_eq_of_far (Or.inl (Or.inr hm.1)) hf.1.le hf.2.le]
    simp only [hΨl, hΨu, hB _ hm, map_add]
    ring
  have DC : ∀ x ∈ uIcc (262 / 256 : ℝ) (5 / 4), D x = conj kC * η.f (x + (3 / 4 : ℝ) * I) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hm : (x : ℂ) + (3 / 4 : ℝ) * I ∈ RightL ∩ RightU :=
      ⟨lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num),
        lineM x (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num) (by norm_num)⟩
    have hf := farLine x (Or.inr (Or.inr hx.1))
    show cutF UU Ψu _ - cutF UL Ψl _ = _
    rw [cutF_eq_of_far (Or.inr hm.2) hf.1.le hf.2.le,
      cutF_eq_of_far (Or.inr hm.1) hf.1.le hf.2.le]
    simp only [hΨl, hΨu, hC _ hm, map_add]
    ring
  rw [integral_congr DA, integral_congr DB, integral_congr DC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at line
  simp only [intervalIntegral.integral_zero, zero_add] at line
  -- the area integrals
  set Sl1 := Icc (122 / 256 : ℝ) (134 / 256) ×ℂ Icc (186 / 256 : ℝ) (3 / 4)
  set Sl2 := Icc (250 / 256 : ℝ) (262 / 256) ×ℂ Icc (186 / 256 : ℝ) (3 / 4)
  set Su1 := Icc (122 / 256 : ℝ) (134 / 256) ×ℂ Icc (3 / 4 : ℝ) (198 / 256)
  set Su2 := Icc (250 / 256 : ℝ) (262 / 256) ×ℂ Icc (3 / 4 : ℝ) (198 / 256)
  have hint_l : IntegrableOn (fun z => lam (fderiv ℝ Tl z)) RLo :=
    integrableOn_lam oL hsl (isCompact_rect _ _ _ _) RLo_subset
  have hint_u : IntegrableOn (fun z => lam (fderiv ℝ Tu z)) RUp :=
    integrableOn_lam oU hsu (isCompact_rect _ _ _ _) RUp_subset
  have d12 : ∀ {a b c d a' b' : ℝ}, b < a' →
      Disjoint (Icc a b ×ℂ Icc c d) (Icc a' b' ×ℂ Icc c d) := fun {a b c d a' b'} h => by
    rw [Set.disjoint_left]; intro W h1 h2
    rw [mem_reProdIm] at h1 h2; linarith [h1.1.2, h2.1.1]
  have split3 : ∀ {T : ℂ → ℂ} {R S1 S2 : Set ℂ}, IntegrableOn (fun z => lam (fderiv ℝ T z)) R →
      S1 ⊆ R → S2 ⊆ R → Disjoint S1 S2 → MeasurableSet S1 → MeasurableSet S2 →
      (∫ z in R, lam (fderiv ℝ T z)) = (∫ z in R \ (S1 ∪ S2), lam (fderiv ℝ T z)) +
        (∫ z in S1, lam (fderiv ℝ T z)) + ∫ z in S2, lam (fderiv ℝ T z) := by
    intro T R S1 S2 hi h1 h2 hd m1 m2
    have hR : R = (R \ (S1 ∪ S2)) ∪ (S1 ∪ S2) := by
      rw [diff_union_self, union_eq_left.mpr (union_subset h1 h2)]
    conv_lhs => rw [hR]
    rw [setIntegral_union disjoint_sdiff_left (m1.union m2) (hi.mono_set diff_subset)
      (hi.mono_set (union_subset h1 h2)), setIntegral_union hd m2 (hi.mono_set h1) (hi.mono_set h2)]
    ring
  have aL := split3 hint_l s1L s2L (d12 (by norm_num)) (measurableSet_rect _ _ _ _)
    (measurableSet_rect _ _ _ _)
  have aU := split3 hint_u s1U s2U (d12 (by norm_num)) (measurableSet_rect _ _ _ _)
    (measurableSet_rect _ _ _ _)
  -- on the exterior parts the cut-off is invisible
  have notSq : ∀ {W : ℂ} {R S1 S2 : Set ℂ}, W ∈ R \ (S1 ∪ S2) → (∀ V ∈ R, V ∈ cSq1 → V ∈ S1) →
      (∀ V ∈ R, V ∈ cSq2 → V ∈ S2) → W ∉ cSq1 ∪ cSq2 := by
    intro W R S1 S2 hW h1 h2 h
    rcases h with h | h
    · exact hW.2 (Or.inl (h1 W hW.1 h))
    · exact hW.2 (Or.inr (h2 W hW.1 h))
  have ptw : ∀ {U : Set ℂ} {F : ℂ → ℂ}, IsOpen U → U ⊆ Dom → (∀ W ∈ U, HasDerivAt F (ω.f W) W) →
      ∀ W ∈ U, W ∉ cSq1 ∪ cSq2 →
      lam (fderiv ℝ (cutF U (fun W => conj (F W) * η.f W)) W) = 2 * I * (conj (ω.f W) * η.f W) := by
    intro U F hU hUD hF W hWU hns
    have hfar := far_of_not_cSq hns
    have hopen : IsOpen {W | W ∈ U ∧ 117 / 5000 < dist W Pt1 ∧ 117 / 5000 < dist W Pt2} :=
      hU.inter ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)))
    have hev : cutF U (fun W => conj (F W) * η.f W) =ᶠ[𝓝 W] fun W => conj (F W) * η.f W := by
      filter_upwards [hopen.mem_nhds ⟨hWU, hfar.1, hfar.2⟩] with W' hW'
      exact cutF_eq_of_far hW'.1 hW'.2.1.le hW'.2.2.le
    have hWD := hUD hWU
    rw [hev.fderiv_eq]
    have hG : HasDerivAt η.f (deriv η.f W) W :=
      ((η.hf W hWD).differentiableAt (isOpen_Dom.mem_nhds hWD)).hasDerivAt
    rw [lam_conj_mul (hF W hWU) hG]
    ring
  have inSl1 : ∀ V ∈ RLo, V ∈ cSq1 → V ∈ Sl1 := fun V h1 h2 => by
    rw [mem_reProdIm] at h1 h2 ⊢; exact ⟨h2.1, ⟨h2.2.1, h1.2.2⟩⟩
  have inSl2 : ∀ V ∈ RLo, V ∈ cSq2 → V ∈ Sl2 := fun V h1 h2 => by
    rw [mem_reProdIm] at h1 h2 ⊢; exact ⟨h2.1, ⟨h2.2.1, h1.2.2⟩⟩
  have inSu1 : ∀ V ∈ RUp, V ∈ cSq1 → V ∈ Su1 := fun V h1 h2 => by
    rw [mem_reProdIm] at h1 h2 ⊢; exact ⟨h2.1, ⟨h1.2.1, h2.2.2⟩⟩
  have inSu2 : ∀ V ∈ RUp, V ∈ cSq2 → V ∈ Su2 := fun V h1 h2 => by
    rw [mem_reProdIm] at h1 h2 ⊢; exact ⟨h2.1, ⟨h1.2.1, h2.2.2⟩⟩
  have mEl : MeasurableSet (RLo \ (Sl1 ∪ Sl2)) :=
    (measurableSet_rect _ _ _ _).diff ((measurableSet_rect _ _ _ _).union (measurableSet_rect _ _ _ _))
  have mEu : MeasurableSet (RUp \ (Su1 ∪ Su2)) :=
    (measurableSet_rect _ _ _ _).diff ((measurableSet_rect _ _ _ _).union (measurableSet_rect _ _ _ _))
  have ptL : ∀ W ∈ RLo \ (Sl1 ∪ Sl2), lam (fderiv ℝ Tl W) = 2 * I * (conj (ω.f W) * η.f W) := by
    intro W hW
    have hns := notSq hW inSl1 inSl2
    exact ptw isOpen_UL UL_Dom hFl W ((RLo_subset hW.1).resolve_right
      (not_Balls_of_far (far_of_not_cSq hns))) hns
  have ptU : ∀ W ∈ RUp \ (Su1 ∪ Su2), lam (fderiv ℝ Tu W) = 2 * I * (conj (ω.f W) * η.f W) := by
    intro W hW
    have hns := notSq hW inSu1 inSu2
    exact ptw isOpen_UU UU_Dom hFu W ((RUp_subset hW.1).resolve_right
      (not_Balls_of_far (far_of_not_cSq hns))) hns
  have eL : (∫ z in RLo \ (Sl1 ∪ Sl2), lam (fderiv ℝ Tl z)) =
      2 * I * ∫ W in RLo \ (Sl1 ∪ Sl2), conj (ω.f W) * η.f W := by
    rw [← MeasureTheory.integral_const_mul]; exact setIntegral_congr_fun mEl ptL
  have eU : (∫ z in RUp \ (Su1 ∪ Su2), lam (fderiv ℝ Tu z)) =
      2 * I * ∫ W in RUp \ (Su1 ∪ Su2), conj (ω.f W) * η.f W := by
    rw [← MeasureTheory.integral_const_mul]; exact setIntegral_congr_fun mEu ptU
  -- the exterior region is the union of its two halves
  have iL : IntegrableOn (fun W => conj (ω.f W) * η.f W) (RLo \ (Sl1 ∪ Sl2)) := by
    have := (hint_l.mono_set (diff_subset (t := Sl1 ∪ Sl2))).const_mul (1 / (2 * I))
    refine IntegrableOn.congr_fun this (fun W hW => ?_) mEl
    rw [ptL W hW]; field_simp
  have iU : IntegrableOn (fun W => conj (ω.f W) * η.f W) (RUp \ (Su1 ∪ Su2)) := by
    have := (hint_u.mono_set (diff_subset (t := Su1 ∪ Su2))).const_mul (1 / (2 * I))
    refine IntegrableOn.congr_fun this (fun W hW => ?_) mEu
    rw [ptU W hW]; field_simp
  have hERc : ERc = (RLo \ (Sl1 ∪ Sl2)) ∪ (RUp \ (Su1 ∪ Su2)) := by
    ext W
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_fRect] at h1
      by_cases h : W.im ≤ 3 / 4
      · have hm : W ∈ RLo := by rw [mem_reProdIm]; exact ⟨h1.1, ⟨h1.2.1, h⟩⟩
        refine Or.inl ⟨hm, fun h' => h2 ?_⟩
        rcases h' with h' | h'
        · exact Or.inl (by rw [mem_reProdIm] at h' ⊢; exact ⟨h'.1, h'.2.1, by linarith [h'.2.2]⟩)
        · exact Or.inr (by rw [mem_reProdIm] at h' ⊢; exact ⟨h'.1, h'.2.1, by linarith [h'.2.2]⟩)
      · push_neg at h
        have hm : W ∈ RUp := by rw [mem_reProdIm]; exact ⟨h1.1, ⟨h.le, h1.2.2⟩⟩
        refine Or.inr ⟨hm, fun h' => h2 ?_⟩
        rcases h' with h' | h'
        · exact Or.inl (by rw [mem_reProdIm] at h' ⊢; exact ⟨h'.1, by linarith [h'.2.1], h'.2.2⟩)
        · exact Or.inr (by rw [mem_reProdIm] at h' ⊢; exact ⟨h'.1, by linarith [h'.2.1], h'.2.2⟩)
    · rintro (h | h)
      · refine ⟨?_, notSq h inSl1 inSl2⟩
        have := h.1; rw [mem_reProdIm] at this; rw [mem_fRect]
        exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
      · refine ⟨?_, notSq h inSu1 inSu2⟩
        have := h.1; rw [mem_reProdIm] at this; rw [mem_fRect]
        exact ⟨this.1, by linarith [this.2.1], this.2.2⟩
  have hnull : volume ((RLo \ (Sl1 ∪ Sl2)) ∩ (RUp \ (Su1 ∪ Su2))) = 0 := by
    refine measure_mono_null (fun W hW => ?_) (volume_im_line (3 / 4))
    have a := hW.1.1; have b := hW.2.1
    rw [mem_reProdIm] at a b
    show W.im = 3 / 4
    linarith [a.2.2, b.2.1]
  have hX : (∫ W in ERc, conj (ω.f W) * η.f W) =
      (∫ W in RLo \ (Sl1 ∪ Sl2), conj (ω.f W) * η.f W) +
        ∫ W in RUp \ (Su1 ∪ Su2), conj (ω.f W) * η.f W := by
    rw [hERc]; exact integral_union_ae hnull mEu.nullMeasurableSet iL iU
  rw [hX]
  linear_combination -spR + sp1 + sp2 - line + aL + aU + gRL + gRU - g1L - g1U - g2L - g2U + eL + eU

end ExtMain

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
