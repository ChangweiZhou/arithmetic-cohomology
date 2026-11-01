module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Arc

/-!
# The new B-loop of the genus-2 member-1 fibres (real positive parameter)

For a parameter `τ` with `τ.value = s ∈ ℝ`, `s > 0`, the new B-loop `b1Chain` of the plumbed
torus fibre is the smooth crossing arc `smoothArc` (`g1 · hseg · g3`, flat chart `(true, true)`)
followed by the neck segment `nk1 = neckCrossing τ (1/2) ∘ herm β β`, `β = −6 / L`,
`L = log s − 2 log (1/2)` (`bet`): the slopes are forced by the two junctions
(`W ↦ 16 (W − p₁)` at `E`, `z ↦ p₂ + s/(16 z)` at the seam).

* `trans_W_neck`, `trans_neck_W`: the two transitions near the junctions;
* `b1Chain τ hs hs0 hb : ChartChain (T1Fib τ) 3`, `b1Chain_closed`;
* `b1_regular`, `b1_join`, `b1_seam`: regularity and the C¹ conditions.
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

/-- The marked torus base charts. -/
abbrev B1 : BaseCharts FlatTorus := torusBase 1 one_pos

theorem hF1 : B1.first ∈ complexGroupoid.maximalAtlas FlatTorus :=
  torusBaseAtlas_mem 1 one_pos markedFirst

theorem hS1 : B1.second ∈ complexGroupoid.maximalAtlas FlatTorus :=
  torusBaseAtlas_mem 1 one_pos markedSecond

/-- **The differential atlas of the plumbed torus fibre.** -/
abbrev T1Fib (τ : Parameter) : FiniteHolAtlas (Fiber B1 τ) :=
  plumbingDifferentialAtlas B1 τ (torusBaseAtlas 1 one_pos) (torusBaseAtlas_mem 1 one_pos) hF1 hS1

/-- The fibre index of the flat chart `(true, true)`. -/
abbrev iW : (torusBaseAtlas 1 one_pos).ι ⊕ Unit := Sum.inl (Sum.inl kW)

section Charts

variable (τ : Parameter)

theorem T1Fib_inl_symm (i : (torusBaseAtlas 1 one_pos).ι) (w : ℂ) :
    ((T1Fib τ).chart (Sum.inl i)).symm w =
      exteriorInclusion B1 τ (((extAtlas 1 one_pos).chart i).symm w) := rfl

theorem T1Fib_inl_apply (i : (torusBaseAtlas 1 one_pos).ι) (x : B1.exterior) :
    (T1Fib τ).chart (Sum.inl i) (exteriorInclusion B1 τ x) =
      (torusBaseAtlas 1 one_pos).chart i x := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart, openAtlas, restrictionChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem T1Fib_inr_apply (z : τ.neck) :
    (T1Fib τ).chart (Sum.inr ()) (neckInclusion B1 τ z) = z := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem T1Fib_inr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    ((T1Fib τ).chart (Sum.inr ())).symm z = neckInclusion B1 τ ⟨z, hz⟩ :=
  neck_differential_chart_symm B1 τ (torusBaseAtlas 1 one_pos) (torusBaseAtlas_mem 1 one_pos) _ _ hz

theorem torusChart_proj {k : Bool × Bool} {W : ℂ} (hW : W ∈ (torusChart 0 1 one_pos k).target) :
    torusChart 0 1 one_pos k (proj 1 one_pos W) = W := by
  rw [← torusChart_symm_eq_proj 1 one_pos k W]
  exact (torusChart 0 1 one_pos k).right_inv hW

theorem first_symm_eq {W : ℂ} :
    B1.first.symm (16 * (W - pt₁ 1)) = proj 1 one_pos W := by
  rw [first_symm, eps_one]
  congr 1
  push_cast
  ring

theorem second_symm_eq (u : ℂ) :
    B1.second.symm u = proj 1 one_pos (pt₂ 1 + (1 / 16 : ℂ) * u) := by
  rw [second_symm, eps_one]
  push_cast
  ring_nf

/-- Near a point `W₀` with `1/64 < |W₀ − p₁| < 1/16` of the working box, the transition
`(true, true) → neck` is `W ↦ 16 (W − p₁)`. -/
theorem trans_W_neck {W₀ : ℂ} (h1 : ‖W₀ - pt₁ 1‖ < 1 / 16) (h2 : 1 / 64 < ‖W₀ - pt₁ 1‖)
    (hr1 : 33 / 64 < W₀.re) (hr2 : W₀.re < 9 / 8) (hi1 : 11 / 16 < W₀.im) (hi2 : W₀.im < 7 / 8) :
    transition (T1Fib τ).chart iW (Sum.inr ()) =ᶠ[𝓝 W₀] fun W => 16 * (W - pt₁ 1) := by
  have cn : Continuous fun W : ℂ => ‖W - pt₁ 1‖ := by fun_prop
  have e1 : ∀ᶠ W in 𝓝 W₀, ‖W - pt₁ 1‖ < 1 / 16 := cn.continuousAt.eventually_lt continuousAt_const h1
  have e2 : ∀ᶠ W in 𝓝 W₀, 1 / 64 < ‖W - pt₁ 1‖ := continuousAt_const.eventually_lt cn.continuousAt h2
  have e3 : ∀ᶠ W in 𝓝 W₀, 33 / 64 < W.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hr1
  have e4 : ∀ᶠ W in 𝓝 W₀, W.re < 9 / 8 :=
    Complex.continuous_re.continuousAt.eventually_lt continuousAt_const hr2
  have e5 : ∀ᶠ W in 𝓝 W₀, 11 / 16 < W.im :=
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hi1
  have e6 : ∀ᶠ W in 𝓝 W₀, W.im < 7 / 8 :=
    Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hi2
  filter_upwards [e1, e2, e3, e4, e5, e6] with W w1 w2 w3 w4 w5 w6
  have h₂ : 1 / 64 < ‖W - pt₂ 1‖ := lt_norm_of_re (by
    rw [sub_pt₂_re]
    have : 1 / 64 < |W.re - 1| := by
      have hre := (Complex.abs_re_le_norm (W - pt₁ 1)).trans_lt w1
      rw [sub_pt₁_re, abs_lt] at hre
      rw [abs_of_neg (by linarith)]; linarith
    exact this)
  have hW := mem_extTarget w3.le w4.le w5.le w6.le w2 h₂
  set x := ((extAtlas 1 one_pos).chart (Sum.inl kW)).symm W with hxdef
  have hxv : (x : FlatTorus) = proj 1 one_pos W := extAtlas_symm_kW hW
  set u : ℂ := 16 * (W - pt₁ 1) with hu
  have hun : ‖u‖ < 1 := by
    rw [hu, norm_mul]; norm_num; linarith
  have hut : u ∈ B1.first.target :=
    markedChart_target 1 one_pos (ball_first 1 one_pos) (by linarith)
  have hsym : B1.first.symm u = (x : FlatTorus) := by rw [hxv, first_symm_eq]
  have hsrc : (x : FlatTorus) ∈ B1.first.source := by
    rw [← hsym]; exact B1.first.map_target hut
  have hBx : B1.first x = u := by rw [← hsym]; exact B1.first.right_inv hut
  have hfs : x ∈ (firstBranch B1 τ).source :=
    firstBranch_mem_source B1 τ x hsrc (by rw [hBx]; exact hun)
  change (T1Fib τ).chart (Sum.inr ()) (((T1Fib τ).chart iW).symm W) = u
  rw [T1Fib_inl_symm, ← hxdef, glue_first B1 τ x hfs, T1Fib_inr_apply, firstBranch_apply _ _ _ hfs,
    hBx]

/-- Near a neck point `z₀` with `s < |z₀| < 4s` (`τ = s` real positive), the transition
`neck → (true, true)` is `z ↦ p₂ + s/(16 z)`. -/
theorem trans_neck_W {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s) {z₀ : ℂ} (h1 : s < ‖z₀‖)
    (h2 : ‖z₀‖ < 4 * s) :
    transition (T1Fib τ).chart (Sum.inr ()) iW =ᶠ[𝓝 z₀]
      fun z => pt₂ 1 + (1 / 16 : ℂ) * ((s : ℂ) / z) := by
  have hsl : s < 1 / 16 := s_lt_sixteenth τ hs
  have e1 : ∀ᶠ z in 𝓝 z₀, s < ‖z‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt h1
  have e2 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 4 * s :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const h2
  filter_upwards [e1, e2] with z hz1 hz2
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; linarith
  have hneck : z ∈ τ.neck := by
    change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact ⟨hz1, by linarith⟩
  set u : ℂ := (s : ℂ) / z with hu
  have hun : ‖u‖ = s / ‖z‖ := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hzpos : 0 < ‖z‖ := by linarith
  have hu1 : ‖u‖ < 1 := by rw [hun, div_lt_one hzpos]; exact hz1
  have hu4 : 1 / 4 < ‖u‖ := by rw [hun, lt_div_iff₀ hzpos]; linarith
  have hut : u ∈ B1.second.target :=
    markedChart_target 1 one_pos (ball_second 1 one_pos) (by linarith)
  have hsrc0 : B1.second.symm u ∈ B1.second.source := B1.second.map_target hut
  have hBx0 : B1.second (B1.second.symm u) = u := B1.second.right_inv hut
  have hext : B1.second.symm u ∈ B1.exterior :=
    B1.second_outer_mem_exterior hsrc0 (by rw [hBx0]; exact hu4)
  set x : B1.exterior := ⟨B1.second.symm u, hext⟩ with hxdef
  have hss : x ∈ (secondBranch B1 τ).source :=
    secondBranch_mem_source B1 τ x hsrc0 (by change ‖B1.second (B1.second.symm u)‖ < 1; rw [hBx0]; exact hu1)
  have hsb : secondBranch B1 τ x = ⟨z, hneck⟩ := by
    apply Subtype.ext
    rw [secondBranch_apply _ _ _ hss]
    change τ.value / B1.second (B1.second.symm u) = z
    rw [hBx0, hs, hu]
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    field_simp
  change (T1Fib τ).chart iW (((T1Fib τ).chart (Sum.inr ())).symm z) = _
  rw [T1Fib_inr_symm τ hneck, ← hsb, ← glue_second B1 τ x hss, T1Fib_inl_apply]
  change torusChart 0 1 one_pos kW (B1.second.symm u) = _
  rw [second_symm_eq]
  apply torusChart_proj
  have hW : ‖(1 / 16 : ℂ) * u‖ < 1 / 16 := by rw [norm_mul]; norm_num; linarith
  have hre := (Complex.abs_re_le_norm _).trans_lt hW
  have him := (Complex.abs_im_le_norm _).trans_lt hW
  rw [abs_lt] at hre him
  apply mem_target_box <;> rw [pt₂_one] <;> simp only [add_re, add_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im] at * <;> linarith

end Charts

/-! ### The neck segment -/

section Neck

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)

/-- The Hermite slope of the neck segment. -/
def bet (s : ℝ) : ℝ := -6 / nL s (1 / 2)

include hs hs0 in
theorem nL_half_neg : nL s (1 / 2) < 0 :=
  nL_neg hs0 (s_lt_r_sq τ hs (1 / 2) hr_half)

include hs hs0 in
theorem bet_pos : 0 < bet s := by
  unfold bet
  exact div_pos_of_neg_of_neg (by norm_num) (nL_half_neg τ hs hs0)

/-- **The neck segment** `neckCrossing τ (1/2) ∘ herm β β`. -/
def nk1 (s : ℝ) (t : ℝ) : ℂ := neckCrossing τ (1 / 2) (herm (bet s) (bet s) t)

variable (hb : bet s + bet s ≤ 3)

theorem nk1_contDiff : ContDiff ℝ 1 (nk1 τ s) :=
  (neckCrossing_smooth τ (1 / 2)).comp (herm_contDiff _ _)

include hs hs0 hb in
theorem nk1_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : nk1 τ s t ∈ τ.neck := by
  have hτr : ‖τ.value‖ < 1 / 2 := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    linarith [s_lt_sixteenth τ hs]
  exact neckCrossing_mem τ (1 / 2) (by norm_num) hr1_half hτr
    (herm_mem (bet_pos τ hs hs0) (bet_pos τ hs hs0) hb ht)

theorem nk1_hasDerivAt (t : ℝ) :
    HasDerivAt (nk1 τ s)
      ((herm' (bet s) (bet s) t : ℂ) *
        (neckCrossing τ (1 / 2) (herm (bet s) (bet s) t) * crossingLog τ (1 / 2))) t := by
  have h := (neckCrossing_hasDerivAt τ (1 / 2) (herm (bet s) (bet s) t)).scomp t
    (herm_hasDerivAt (bet s) (bet s) t)
  rw [Complex.real_smul] at h
  exact h

theorem nk1_zero : nk1 τ s 0 = neckCrossing τ (1 / 2) 0 := by simp [nk1]
theorem nk1_one : nk1 τ s 1 = neckCrossing τ (1 / 2) 1 := by simp [nk1]

include hs in
theorem nk1_one_val : nk1 τ s 1 = ((2 * s : ℝ) : ℂ) := by
  rw [nk1_one, neckCrossing_one τ (1 / 2) (by norm_num), hs]; push_cast; ring

theorem nk1_zero_val : nk1 τ s 0 = ((1 / 2 : ℝ) : ℂ) := by
  rw [nk1_zero, neckCrossing_zero τ (1 / 2) (by norm_num)]

end Neck

/-! ### The chain -/

section Chain

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

/-- The smooth exterior arc pushed into the fibre. -/
abbrev extArc1 : ChartChain (T1Fib τ) 2 :=
  exteriorChartChain (B := B1) (S := torusBaseAtlas 1 one_pos) τ (torusBaseAtlas_mem 1 one_pos)
    hF1 hS1 arcChain

/-- **The chain of the new B-loop of the torus fibre**: `g1 · hseg · g3 · nk1`. -/
def b1Chain : ChartChain (T1Fib τ) 3 :=
  (extArc1 τ).appendSegment (Sum.inr ()) (nk1 τ s) (nk1_contDiff τ) (by
      intro t ht
      change nk1 τ s t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      exact nk1_mem τ hs hs0 hb (by simpa only [uIcc_of_le zero_le_one] using ht))
    (by
      rw [exteriorChartChain_finish, nk1_zero]
      change exteriorInclusion B1 τ smoothArc.chain.finish = _
      rw [smoothArc.finish_eq]
      exact (neck_crossing_chart_start B1 τ (torusBaseAtlas 1 one_pos)
        (torusBaseAtlas_mem 1 one_pos) _ _ (1 / 2) hr_half hr1_half).symm)

theorem b1Chain_closed :
    (b1Chain τ hs hs0 hb).finish = (b1Chain τ hs hs0 hb).start := by
  rw [b1Chain, ChartChain.appendSegment_finish, ChartChain.appendSegment_start,
    exteriorChartChain_start, nk1_one,
    neck_crossing_chart_finish B1 τ (torusBaseAtlas 1 one_pos) (torusBaseAtlas_mem 1 one_pos) _ _
      (1 / 2) hr_half hr1_half]
  change _ = exteriorInclusion B1 τ smoothArc.chain.start
  rw [smoothArc.start_eq]

theorem b1Chain_index_cs (j : Fin 3) : (b1Chain τ hs hs0 hb).index j.castSucc = iW := by
  change Fin.lastCases (motive := fun _ => (T1Fib τ).ι) (Sum.inr ()) (extArc1 τ).index
    j.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

theorem b1Chain_curve_cs (j : Fin 3) : (b1Chain τ hs hs0 hb).curve j.castSucc = arcCurve j := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (nk1 τ s) (extArc1 τ).curve j.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

theorem b1Chain_index_last : (b1Chain τ hs hs0 hb).index (Fin.last 3) = Sum.inr () := by
  change Fin.lastCases (motive := fun _ => (T1Fib τ).ι) (Sum.inr ()) (extArc1 τ).index
    (Fin.last 3) = _
  rw [Fin.lastCases_last]

theorem b1Chain_curve_last : (b1Chain τ hs hs0 hb).curve (Fin.last 3) = nk1 τ s := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (nk1 τ s) (extArc1 τ).curve (Fin.last 3) = _
  rw [Fin.lastCases_last]

theorem b1Chain_index0 : (b1Chain τ hs hs0 hb).index 0 = iW := b1Chain_index_cs τ hs hs0 hb 0
theorem b1Chain_index1 : (b1Chain τ hs hs0 hb).index 1 = iW := b1Chain_index_cs τ hs hs0 hb 1
theorem b1Chain_index2 : (b1Chain τ hs hs0 hb).index 2 = iW := b1Chain_index_cs τ hs hs0 hb 2
theorem b1Chain_index3 : (b1Chain τ hs hs0 hb).index 3 = Sum.inr () :=
  b1Chain_index_last τ hs hs0 hb
theorem b1Chain_curve0 : (b1Chain τ hs hs0 hb).curve 0 = g1 := b1Chain_curve_cs τ hs hs0 hb 0
theorem b1Chain_curve1 : (b1Chain τ hs hs0 hb).curve 1 = hseg := b1Chain_curve_cs τ hs hs0 hb 1
theorem b1Chain_curve2 : (b1Chain τ hs hs0 hb).curve 2 = g3 := b1Chain_curve_cs τ hs hs0 hb 2
theorem b1Chain_curve3 : (b1Chain τ hs hs0 hb).curve 3 = nk1 τ s := b1Chain_curve_last τ hs hs0 hb

/-! ### Regularity and the C¹ conditions -/

theorem g1_deriv (t : ℝ) : deriv g1 t = (x1' t : ℂ) + (y1' t : ℂ) * I := (g1_hasDerivAt t).deriv
theorem hseg_deriv (t : ℝ) : deriv hseg t = (x2' t : ℂ) := by
  rw [(hseg_hasDerivAt t).deriv]; simp
theorem g3_deriv (t : ℝ) : deriv g3 t = (x3' t : ℂ) + (y3' t : ℂ) * I := (g3_hasDerivAt t).deriv

include hs hs0 in
theorem crossingLog_half : crossingLog τ (1 / 2) = ((nL s (1 / 2) : ℝ) : ℂ) :=
  crossingLog_real τ hs hs0 (1 / 2) hr_half

include hs hs0 in
theorem nk1_deriv (t : ℝ) : deriv (nk1 τ s) t =
    ((herm' (bet s) (bet s) t * (1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t)) *
      nL s (1 / 2) : ℝ) : ℂ) := by
  rw [(nk1_hasDerivAt τ t).deriv, neckCrossing_real τ hs hs0 (1 / 2) hr_half,
    crossingLog_half τ hs hs0]
  push_cast; ring

theorem b1_regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1, deriv ((b1Chain τ hs hs0 hb).curve k) t ≠ 0 := by
  intro k t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  obtain ⟨h0, h1⟩ := ht'
  fin_cases k
  · change deriv ((b1Chain τ hs hs0 hb).curve 0) t ≠ 0
    rw [b1Chain_curve0, g1_deriv]
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [x1', y1'] at hr hi
    rcases hi with hi | hi <;> [skip; skip] <;> nlinarith
  · change deriv ((b1Chain τ hs hs0 hb).curve 1) t ≠ 0
    rw [b1Chain_curve1, hseg_deriv]
    have : x2' t < 0 := by unfold x2'; nlinarith
    exact_mod_cast this.ne
  · change deriv ((b1Chain τ hs hs0 hb).curve 2) t ≠ 0
    rw [b1Chain_curve2, g3_deriv]
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hr
    have : x3' t < 0 := by unfold x3'; nlinarith [sq_nonneg (t - 1 / 2)]
    linarith
  · change deriv ((b1Chain τ hs hs0 hb).curve 3) t ≠ 0
    rw [b1Chain_curve3, nk1_deriv τ hs hs0]
    have hL := nL_half_neg τ hs hs0
    have hh := herm'_pos (bet_pos τ hs hs0) (bet_pos τ hs hs0) hb ⟨h0, h1⟩
    have : herm' (bet s) (bet s) t * (1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t)) *
        nL s (1 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hh.ne' (by positivity)) hL.ne
    exact_mod_cast this

theorem g1_mem_fib {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g1 t ∈ ((T1Fib τ).chart iW).target :=
  g1_mem ht

theorem mem_fib_of_ext {W : ℂ} (h : W ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target) :
    W ∈ ((T1Fib τ).chart iW).target := h

theorem b1_join : ∀ k : Fin 3,
    deriv (transition (T1Fib τ).chart ((b1Chain τ hs hs0 hb).index k.castSucc)
        ((b1Chain τ hs hs0 hb).index k.succ))
        ((b1Chain τ hs hs0 hb).curve k.castSucc 1) *
      deriv ((b1Chain τ hs hs0 hb).curve k.castSucc) 1 =
      deriv ((b1Chain τ hs hs0 hb).curve k.succ) 0 := by
  intro k
  fin_cases k
  · change deriv (transition (T1Fib τ).chart ((b1Chain τ hs hs0 hb).index 0)
        ((b1Chain τ hs hs0 hb).index 1)) ((b1Chain τ hs hs0 hb).curve 0 1) *
      deriv ((b1Chain τ hs hs0 hb).curve 0) 1 = deriv ((b1Chain τ hs hs0 hb).curve 1) 0
    rw [b1Chain_index0, b1Chain_index1, b1Chain_curve0, b1Chain_curve1,
      transition_deriv_self _ _ (g1_mem_fib τ (by simp)), one_mul, g1_deriv, hseg_deriv]
    apply Complex.ext <;> simp [x1', y1', x2'] <;> norm_num
  · change deriv (transition (T1Fib τ).chart ((b1Chain τ hs hs0 hb).index 1)
        ((b1Chain τ hs hs0 hb).index 2)) ((b1Chain τ hs hs0 hb).curve 1 1) *
      deriv ((b1Chain τ hs hs0 hb).curve 1) 1 = deriv ((b1Chain τ hs hs0 hb).curve 2) 0
    rw [b1Chain_index1, b1Chain_index2, b1Chain_curve1, b1Chain_curve2,
      transition_deriv_self _ _ (mem_fib_of_ext τ (hseg_mem (t := 1) (by simp))), one_mul, hseg_deriv,
      g3_deriv]
    apply Complex.ext <;> simp [x2', x3', y3'] <;> norm_num
  · change deriv (transition (T1Fib τ).chart ((b1Chain τ hs hs0 hb).index 2)
        ((b1Chain τ hs hs0 hb).index 3)) ((b1Chain τ hs hs0 hb).curve 2 1) *
      deriv ((b1Chain τ hs hs0 hb).curve 2) 1 = deriv ((b1Chain τ hs hs0 hb).curve 3) 0
    rw [b1Chain_index2, b1Chain_index3, b1Chain_curve2, b1Chain_curve3, g3_one]
    have hE : ((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I - pt₁ 1 = ((1 / 32 : ℝ) : ℂ) := by
      rw [pt₁_one]; push_cast; ring
    have hn : ‖((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I - pt₁ 1‖ = 1 / 32 := by
      rw [hE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [(trans_W_neck τ (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).deriv_eq]
    have hd : deriv (fun W : ℂ => 16 * (W - pt₁ 1)) (((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I) =
        16 := by
      have := (((hasDerivAt_id (((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I)).sub_const
        (pt₁ 1)).const_mul (16 : ℂ))
      simpa using this.deriv
    rw [hd, g3_deriv, nk1_deriv τ hs hs0, herm_zero, herm'_zero, mul_zero, Real.exp_zero,
      bet]
    have hL := (nL_half_neg τ hs hs0).ne
    apply Complex.ext <;> simp [x3', y3'] <;> field_simp <;> norm_num

theorem b1_seam :
    deriv (transition (T1Fib τ).chart ((b1Chain τ hs hs0 hb).index (Fin.last 3))
        ((b1Chain τ hs hs0 hb).index 0))
        ((b1Chain τ hs hs0 hb).curve (Fin.last 3) 1) *
      deriv ((b1Chain τ hs hs0 hb).curve (Fin.last 3)) 1 =
      deriv ((b1Chain τ hs hs0 hb).curve 0) 0 := by
  rw [b1Chain_index_last, b1Chain_index0, b1Chain_curve_last, b1Chain_curve0,
    nk1_one_val τ hs]
  have hn : ‖((2 * s : ℝ) : ℂ)‖ = 2 * s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [(trans_neck_W τ hs hs0 (by rw [hn]; linarith) (by rw [hn]; linarith)).deriv_eq]
  have hz0 : ((2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * s) ≠ 0)
  have hd : deriv (fun z : ℂ => pt₂ 1 + (1 / 16 : ℂ) * ((s : ℂ) / z)) ((2 * s : ℝ) : ℂ) =
      (1 / 16 : ℂ) * (-(s : ℂ) / ((2 * s : ℝ) : ℂ) ^ 2) := by
    have h := (((hasDerivAt_inv hz0).const_mul (s : ℂ)).const_mul (1 / 16 : ℂ)).const_add (pt₂ 1)
    have e : (fun z : ℂ => pt₂ 1 + (1 / 16 : ℂ) * ((s : ℂ) / z)) =
        fun z => pt₂ 1 + (1 / 16 : ℂ) * ((s : ℂ) * z⁻¹) := by funext z; ring
    rw [e, h.deriv]
    ring
  rw [hd, nk1_deriv τ hs hs0, herm_one, herm'_one, mul_one, g1_deriv, bet]
  have hL := (nL_half_neg τ hs hs0).ne
  have hexp : Real.exp (nL s (1 / 2)) = 4 * s := by
    rw [nL, Real.exp_sub, Real.exp_log hs0, show (2 : ℝ) * Real.log (1 / 2) = Real.log ((1 / 2) ^ 2)
      by rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    ring
  rw [hexp]
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hL' : ((nL s (1 / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL
  have hx : (x1' 0 : ℂ) + (y1' 0 : ℂ) * I = (3 / 16 : ℂ) := by simp [x1', y1']
  rw [hx]
  push_cast
  field_simp
  ring

end Chain

end ArithCoh.Jorgenson.Degeneration.PairZero
