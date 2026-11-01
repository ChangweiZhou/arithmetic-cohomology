module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Embed

/-!
# The periods of the new B-loop of the torus fibre are Codex's crossing periods

For **every** differential `ω` of the fibre atlas `T1Fib τ`,
`(b1Chain τ …).integral ω = (crossingArc 1 … (1/2)).chartChain ….integral ω`
(`b1Chain_integral`): Codex's crossing B-chain is `cChain` (`S ↑ C₂ ← C₁′ ↓ E`) followed by the
neck segment `neckCrossing τ (1/2)`.

* the neck segments agree by reparametrization (`period_comp_reparam`);
* `hseg` is the reparametrized straight segment `C₂ → K`, and Codex's segment `C₂ → C₁′` splits
  at `K` (`period_seg_split`);
* `g1` and Codex's `S → C₂` lie in the disk `B(c₁, 7/160)`, `g3`, `K → C₁′` and `C₁′ → E` in the
  disk `B(c₃, 3/40)`; both disks lie in the target of the flat fibre chart (they avoid the
  deleted disks), where the coefficient of `ω` is holomorphic and has a primitive
  (`DifferentiableOn.isExactOn_ball`); every period along a C¹ curve in such a disk is the
  difference of the primitive (`period_eq_sub_of_primitive`).

Hence `b1Loop_crossingPeriods`: the `crossing_periods` field for the member-1 Fay forms.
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

/-! ### Periods through a primitive -/

section Generic

variable {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **FTC for periods**: along a C¹ curve inside a set where the coefficient has a primitive `F`,
the period is `F (γ 1) − F (γ 0)`. -/
theorem period_eq_sub_of_primitive (ω : Differential S ℂ) (i : S.ι) {U : Set ℂ} {F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (coefficient ω i z) z) (hU : U ⊆ (S.chart i).target)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) :
    period ω i γ = F (γ 1) - F (γ 0) := by
  have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    ((hγ.differentiable (by norm_num)) x).hasDerivAt
  unfold period
  have hG : ContinuousOn (fun t => deriv γ t • coefficient ω i (γ t)) (Icc 0 1) :=
    hγ.continuous_deriv_one.continuousOn.smul
      ((coefficient_holomorphic ω i).continuousOn.comp hγ.continuous.continuousOn
        (fun t ht => hU (hγU t ht)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (γ t)) ?_ ?_
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h := (hF (γ t) (hγU t ht)).comp t (hγd t)
    rw [smul_eq_mul, mul_comm]
    exact h
  · exact hG.intervalIntegrable_of_Icc zero_le_one

/-- A disk in a chart target on which the coefficient of `ω` is holomorphic has a primitive. -/
theorem exists_primitive_ball (ω : Differential S ℂ) (i : S.ι) {c : ℂ} {R : ℝ}
    (hB : Metric.ball c R ⊆ (S.chart i).target) :
    ∃ F : ℂ → ℂ, ∀ z ∈ Metric.ball c R, HasDerivAt F (coefficient ω i z) z :=
  ((coefficient_holomorphic ω i).mono hB).isExactOn_ball

/-- **Two C¹ curves with the same endpoints in such a disk have the same period.** -/
theorem period_eq_of_ball (ω : Differential S ℂ) (i : S.ι) {c : ℂ} {R : ℝ}
    (hB : Metric.ball c R ⊆ (S.chart i).target) (γ δ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hδ : ContDiff ℝ 1 δ) (hγB : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball c R)
    (hδB : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ Metric.ball c R) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1) :
    period ω i γ = period ω i δ := by
  obtain ⟨F, hF⟩ := exists_primitive_ball ω i hB
  rw [period_eq_sub_of_primitive ω i hF hB γ hγ hγB, period_eq_sub_of_primitive ω i hF hB δ hδ hδB,
    h0, h1]

/-- Two consecutive curves against one: `γ₁ · γ₂` and `δ` with the same endpoints in a disk. -/
theorem period_add_eq_of_ball (ω : Differential S ℂ) (i : S.ι) {c : ℂ} {R : ℝ}
    (hB : Metric.ball c R ⊆ (S.chart i).target) (γ₁ γ₂ δ : ℝ → ℂ) (h₁ : ContDiff ℝ 1 γ₁)
    (h₂ : ContDiff ℝ 1 γ₂) (hδ : ContDiff ℝ 1 δ)
    (h₁B : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ Metric.ball c R)
    (h₂B : ∀ t ∈ Icc (0 : ℝ) 1, γ₂ t ∈ Metric.ball c R)
    (hδB : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ Metric.ball c R) (h0 : γ₁ 0 = δ 0) (hm : γ₁ 1 = γ₂ 0)
    (h1 : γ₂ 1 = δ 1) :
    period ω i γ₁ + period ω i γ₂ = period ω i δ := by
  obtain ⟨F, hF⟩ := exists_primitive_ball ω i hB
  rw [period_eq_sub_of_primitive ω i hF hB γ₁ h₁ h₁B, period_eq_sub_of_primitive ω i hF hB γ₂ h₂ h₂B,
    period_eq_sub_of_primitive ω i hF hB δ hδ hδB, ← h0, hm, ← h1]
  ring

/-- **Splitting a straight segment** at the fraction `l`. -/
theorem period_seg_split (ω : Differential S ℂ) (i : S.ι) (W D : ℂ) (l : ℝ) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, seg W D t ∈ (S.chart i).target) :
    period ω i (seg W D) =
      period ω i (seg W ((l : ℂ) * D)) + period ω i (seg (W + (l : ℂ) * D) (((1 - l : ℝ) : ℂ) * D)) := by
  set F : ℝ → ℂ := fun u => D * coefficient ω i (W + (u : ℂ) * D) with hFdef
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine continuousOn_const.mul ((coefficient_holomorphic ω i).continuousOn.comp
      (by fun_prop) (fun t ht => ?_))
    have := hmem t ht
    simpa [seg] using this
  have hd : ∀ (W' D' : ℂ) t, deriv (seg W' D') t = D' := fun W' D' t => (seg_hasDerivAt W' D' t).deriv
  have e0 : period ω i (seg W D) = ∫ u in (0 : ℝ)..1, F u := by
    unfold period
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hd, smul_eq_mul, hFdef, seg]
  have e1 : period ω i (seg W ((l : ℂ) * D)) = ∫ u in (0 : ℝ)..l, F u := by
    unfold period
    rw [show (∫ u in (0 : ℝ)..l, F u) = ∫ u in l * 0..l * 1, F u by simp,
      ← intervalIntegral.smul_integral_comp_mul_left]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hd, smul_eq_mul, hFdef, seg, Complex.real_smul]
    push_cast; ring_nf
  have e2 : period ω i (seg (W + (l : ℂ) * D) (((1 - l : ℝ) : ℂ) * D)) = ∫ u in l..1, F u := by
    unfold period
    rw [show (∫ u in l..1, F u) = ∫ u in (1 - l) * 0 + l..(1 - l) * 1 + l, F u by
      congr 1 <;> ring, ← intervalIntegral.smul_integral_comp_mul_add]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hd, smul_eq_mul, hFdef, seg, Complex.real_smul]
    push_cast; ring_nf
  rw [e0, e1, e2, intervalIntegral.integral_add_adjacent_intervals]
  · exact (hFc.mono (by rw [uIcc_of_le hl0]; exact Icc_subset_Icc le_rfl hl1)).intervalIntegrable
  · exact (hFc.mono (by rw [uIcc_of_le hl1]; exact Icc_subset_Icc hl0 le_rfl)).intervalIntegrable

end Generic

/-! ### The two disks -/

theorem mem_ball_of_sq {W c : ℂ} {R : ℝ} (hR : 0 < R)
    (h : (W.re - c.re) ^ 2 + (W.im - c.im) ^ 2 < R ^ 2) : W ∈ Metric.ball c R := by
  rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hR]
  exact h

theorem re_im_of_ball {W c : ℂ} {R : ℝ} (h : W ∈ Metric.ball c R) :
    |W.re - c.re| < R ∧ |W.im - c.im| < R := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have h1 : |(W - c).re| ≤ ‖W - c‖ := Complex.abs_re_le_norm _
  have h2 : |(W - c).im| ≤ ‖W - c‖ := Complex.abs_im_le_norm _
  simp only [sub_re, sub_im] at h1 h2
  exact ⟨h1.trans_lt h, h2.trans_lt h⟩

theorem far_of_ball {W c p : ℂ} {R d : ℝ} (h : W ∈ Metric.ball c R) (hd : R + d ≤ ‖c - p‖) :
    d < ‖W - p‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have hcw : ‖c - W‖ < R := by rwa [norm_sub_rev] at h
  have : ‖c - p‖ ≤ ‖c - W‖ + ‖W - p‖ := by
    calc ‖c - p‖ = ‖(c - W) + (W - p)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  linarith

theorem le_norm_of_sq {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : a ≤ ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.le_sqrt_of_sq_le h

/-- The first disk `B(c₁, 7/160)`, `c₁ = 1 + 7/128 + (3/4 + 1/32) i`. -/
def c₁ : ℂ := ((1 + 7 / 128 : ℝ) : ℂ) + ((3 / 4 + 1 / 32 : ℝ) : ℂ) * I
/-- The second disk `B(c₃, 3/40)`, `c₃ = 19/32 + 25/32 i`. -/
def c₃ : ℂ := ((19 / 32 : ℝ) : ℂ) + ((25 / 32 : ℝ) : ℂ) * I

theorem ball₁_sub : Metric.ball c₁ (7 / 160) ⊆ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  intro W hW
  obtain ⟨hr, hi⟩ := re_im_of_ball hW
  simp only [c₁, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hr hi
  rw [abs_lt] at hr hi
  have hfar : 1 / 64 < ‖W - pt₂ 1‖ := far_of_ball hW (by
    refine le_norm_of_sq ?_ ?_
    · norm_num
    · rw [pt₂_one]; simp [c₁]; norm_num)
  refine mem_extTarget (by linarith) (by linarith) (by linarith) (by linarith)
    (lt_norm_of_re ?_) hfar
  rw [sub_pt₁_re, abs_of_pos (by linarith)]; linarith

theorem ball₃_sub : Metric.ball c₃ (3 / 40) ⊆ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  intro W hW
  obtain ⟨hr, hi⟩ := re_im_of_ball hW
  simp only [c₃, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im] at hr hi
  rw [abs_lt] at hr hi
  have hfar : 1 / 64 < ‖W - pt₁ 1‖ := far_of_ball hW (by
    refine le_norm_of_sq ?_ ?_
    · norm_num
    · rw [pt₁_one]; simp [c₃]; norm_num)
  refine mem_extTarget (by norm_num at hr ⊢; linarith) (by linarith) (by linarith) (by linarith)
    hfar (lt_norm_of_re ?_)
  rw [sub_pt₂_re, abs_of_neg (by linarith)]; linarith

theorem mem_ball₁ {W : ℂ} (hr1 : 33 / 32 ≤ W.re) (hr2 : W.re ≤ 33 / 32 + 3 / 64)
    (hi1 : 3 / 4 ≤ W.im) (hi2 : W.im ≤ 13 / 16) : W ∈ Metric.ball c₁ (7 / 160) := by
  apply mem_ball_of_sq (by norm_num)
  simp only [c₁, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im]
  nlinarith

theorem mem_ball₃ {W : ℂ} (hr1 : 17 / 32 ≤ W.re) (hr2 : W.re ≤ 21 / 32)
    (hi1 : 3 / 4 ≤ W.im) (hi2 : W.im ≤ 13 / 16) : W ∈ Metric.ball c₃ (3 / 40) := by
  apply mem_ball_of_sq (by norm_num)
  simp only [c₃, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im]
  nlinarith

/-! ### Codex's crossing segments, numerically -/

theorem cW0_eq : cW 1 (1 / 2) 0 = ((33 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I := by
  simp only [cW, Matrix.cons_val_zero, pt₂_one, eps_one]; push_cast; ring
theorem cW1_eq : cW 1 (1 / 2) 1 = ((33 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp only [cW, Matrix.cons_val_one, Matrix.cons_val_zero, pt₂_one, eps_one]; push_cast; ring
theorem cW2_eq : cW 1 (1 / 2) 2 = ((17 / 32 : ℝ) : ℂ) + ((13 / 16 : ℝ) : ℂ) * I := by
  simp only [cW, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pt₁_one, eps_one]
  push_cast; ring
theorem cD0_eq : cD 1 0 = ((1 / 16 : ℝ) : ℂ) * I := by
  simp only [cD, Matrix.cons_val_zero, eps_one]
theorem cD1_eq : cD 1 1 = ((-1 / 2 : ℝ) : ℂ) := by
  simp only [cD, Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
theorem cD2_eq : cD 1 2 = -(((1 / 16 : ℝ) : ℂ) * I) := by
  simp only [cD, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, eps_one]

theorem seg_re' (W D : ℂ) (t : ℝ) : (seg W D t).re = W.re + t * D.re := by simp [seg]
theorem seg_im' (W D : ℂ) (t : ℝ) : (seg W D t).im = W.im + t * D.im := by simp [seg]

/-- Points of Codex's horizontal segment from `C₂` (fraction `≤ 1`). -/
theorem segC2_mem {D : ℂ} {t l : ℝ} (hD : D = ((-1 / 2 : ℝ) : ℂ)) (h0 : 0 ≤ t * l)
    (h1 : t * l ≤ 1) :
    seg (cW 1 (1 / 2) 1) (((l : ℝ) : ℂ) * D) t ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
  have hre : (seg (cW 1 (1 / 2) 1) (((l : ℝ) : ℂ) * D) t).re = 33 / 32 - t * l / 2 := by
    rw [cW1_eq, hD]; simp [seg]; ring
  have him : (seg (cW 1 (1 / 2) 1) (((l : ℝ) : ℂ) * D) t).im = 13 / 16 := by
    rw [cW1_eq, hD]; simp [seg]
  refine mem_extTarget (by rw [hre]; linarith) (by rw [hre]; linarith) (by rw [him]; norm_num)
    (by rw [him]; norm_num) (lt_norm_of_im ?_) (lt_norm_of_im ?_)
  · rw [sub_pt₁_im, him]; norm_num [abs_of_pos]
  · rw [sub_pt₂_im, him]; norm_num [abs_of_pos]

/-! ### The exterior periods -/

section Ext

variable {τ : Parameter} (ω : Differential (T1Fib τ) ℂ)

theorem fibTarget_eq : ((T1Fib τ).chart iW).target =
    ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := rfl

theorem ball₁_sub' : Metric.ball c₁ (7 / 160) ⊆ ((T1Fib τ).chart iW).target := ball₁_sub
theorem ball₃_sub' : Metric.ball c₃ (3 / 40) ⊆ ((T1Fib τ).chart iW).target := ball₃_sub

/-- `g1` against Codex's `S → C₂`. -/
theorem period_g1 : period ω iW g1 = period ω iW (seg (cW 1 (1 / 2) 0) (cD 1 0)) := by
  apply period_eq_of_ball ω iW ball₁_sub' g1 _ g1_contDiff (seg_contDiff _ _)
  · intro t ht
    have := x1_bounds ht; have := y1_bounds ht
    exact mem_ball₁ (by simp [g1]; linarith) (by simp [g1]; linarith) (by simp [g1]; linarith)
      (by simp [g1]; linarith)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball₁ <;> rw [cW0_eq, cD0_eq] <;> simp [seg] <;> nlinarith
  · rw [g1_zero, cW0_eq]; simp [seg]
  · rw [g1_one, cW0_eq, cD0_eq]; simp [seg]; push_cast; ring

/-- `hseg` is the reparametrized straight segment `C₂ → K`. -/
theorem period_hseg :
    period ω iW hseg = period ω iW (seg (cW 1 (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cD 1 1)) := by
  have hlin : hseg = seg (cW 1 (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cD 1 1) ∘
      (fun t => t / 2 + 3 / 2 * t ^ 2 - t ^ 3) := by
    funext t
    rw [cW1_eq, cD1_eq]
    simp only [hseg, mkC, x2, y2, seg, Function.comp]
    push_cast
    ring
  rw [hlin]
  apply period_comp_reparam ω iW _ (seg_contDiff _ _)
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    exact segC2_mem (l := 3 / 4) cD1_eq (by nlinarith) (by nlinarith)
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

/-- `g3` against the tail `K → C₁′` and Codex's `C₁′ → E`. -/
theorem period_g3 :
    period ω iW (seg (cW 1 (1 / 2) 1 + ((3 / 4 : ℝ) : ℂ) * cD 1 1) (((1 - 3 / 4 : ℝ) : ℂ) * cD 1 1)) +
      period ω iW (seg (cW 1 (1 / 2) 2) (cD 1 2)) = period ω iW g3 := by
  apply period_add_eq_of_ball ω iW ball₃_sub' _ _ g3 (seg_contDiff _ _) (seg_contDiff _ _)
    g3_contDiff
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball₃ <;> rw [cW1_eq, cD1_eq] <;> simp [seg] <;> nlinarith
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    apply mem_ball₃ <;> rw [cW2_eq, cD2_eq] <;> simp [seg] <;> nlinarith
  · intro t ht
    have := x3_bounds ht; have := y3_bounds ht
    exact mem_ball₃ (by simp [g3]; linarith) (by simp [g3]; linarith) (by simp [g3]; linarith)
      (by simp [g3]; linarith)
  · rw [g3_zero, cW1_eq, cD1_eq]; simp [seg]; push_cast; ring
  · rw [cW1_eq, cD1_eq, cW2_eq]; simp [seg]; push_cast; ring
  · rw [g3_one, cW2_eq, cD2_eq]; simp [seg]; push_cast; ring

/-- Codex's segment `C₂ → C₁′` splits at `K`. -/
theorem period_seg1 :
    period ω iW (seg (cW 1 (1 / 2) 1) (cD 1 1)) =
      period ω iW (seg (cW 1 (1 / 2) 1) (((3 / 4 : ℝ) : ℂ) * cD 1 1)) +
        period ω iW (seg (cW 1 (1 / 2) 1 + ((3 / 4 : ℝ) : ℂ) * cD 1 1)
          (((1 - 3 / 4 : ℝ) : ℂ) * cD 1 1)) := by
  apply period_seg_split ω iW _ _ (3 / 4) (by norm_num) (by norm_num)
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have := segC2_mem (D := cD 1 1) (t := t) (l := 1) cD1_eq (by linarith) (by nlinarith)
  simpa using this

end Ext

/-! ### The crossing periods -/

section Cross

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

/-- Codex's crossing B-chain of the torus fibre. -/
abbrev codexCross : ChartChain (T1Fib τ) ((crossingArc 1 one_pos (1 / 2) hr_half hr1_half).n + 1) :=
  (crossingArc 1 one_pos (1 / 2) hr_half hr1_half).chartChain B1 τ (torusBaseAtlas 1 one_pos)
    (torusBaseAtlas_mem 1 one_pos) hF1 hS1

theorem cIdx_eq (k : Fin 3) : (Sum.inl (cIdx k) : (torusBaseAtlas 1 one_pos).ι) = Sum.inl kW := by
  fin_cases k <;> rfl

/-- The exterior parts agree. -/
theorem arc_integral (ω : Differential (T1Fib τ) ℂ) :
    (extArc1 τ).integral ω =
      (exteriorChartChain (B := B1) (S := torusBaseAtlas 1 one_pos) τ (torusBaseAtlas_mem 1 one_pos)
        hF1 hS1 (cChain 1 one_pos (1 / 2) hr_half hr1_half)).integral ω := by
  unfold ChartChain.integral
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change period ω iW g1 + period ω iW hseg + period ω iW g3 =
    period ω (Sum.inl (Sum.inl (cIdx 0))) (seg (cW 1 (1 / 2) 0) (cD 1 0)) +
      period ω (Sum.inl (Sum.inl (cIdx 1))) (seg (cW 1 (1 / 2) 1) (cD 1 1)) +
      period ω (Sum.inl (Sum.inl (cIdx 2))) (seg (cW 1 (1 / 2) 2) (cD 1 2))
  rw [cIdx_eq, cIdx_eq, cIdx_eq, period_g1, period_hseg, ← period_g3, period_seg1]
  ring

include hs hs0 hb in
/-- **The new B-loop has Codex's crossing periods, for every differential.** -/
theorem b1Chain_integral (ω : Differential (T1Fib τ) ℂ) :
    (b1Chain τ hs hs0 hb).integral ω = (codexCross τ).integral ω := by
  rw [b1Chain, ChartChain.appendSegment_integral, CrossingArc.chartChain_integral]
  have hneck : period ω (Sum.inr ()) (nk1 τ s) = period ω (Sum.inr ()) (neckCrossing τ (1 / 2)) := by
    have hb0 := bet_pos τ hs hs0
    apply period_comp_reparam ω (Sum.inr ()) (neckCrossing τ (1 / 2)) (neckCrossing_smooth τ _)
    · intro t ht
      change neckCrossing τ (1 / 2) t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      have hτr : ‖τ.value‖ < 1 / 2 := by
        rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
        linarith [s_lt_sixteenth τ hs]
      exact neckCrossing_mem τ (1 / 2) (by norm_num) hr1_half hτr ht
    · exact herm_hasDerivAt _ _
    · unfold herm'; fun_prop
    · simp
    · simp
    · exact fun t ht => herm_mem hb0 hb0 hb ht
  rw [hneck]
  congr 1
  exact arc_integral τ ω

include hs hs0 hb in
/-- **`crossing_periods`** for the member-1 data (any seeds `N` with B-period data `P` whose
crossing arc is `crossingArc 1 … (1/2)`). -/
theorem b1Loop_integral (ω : Differential (T1Fib τ) ℂ) :
    (b1Loop τ hs hs0 hb).chain.integral ω = (codexCross τ).integral ω :=
  b1Chain_integral τ hs hs0 hb ω

end Cross

end ArithCoh.Jorgenson.Degeneration.PairZero
