module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsPlanar
public import RequestProject.Jorgenson.Degeneration.TowerDualFormsLog
public import RequestProject.Jorgenson.Degeneration.TowerGlueFibre

/-!
# Route D (N4/N9): the neck form `η = dλ(|z|)` on a plumbing fibre

On the plumbing fibre `Fiber R τ` (atlas `plumbingDifferentialAtlas`), with the radial step
`stepB τ` (`= 1` on `[0, stepIn]`, `= 0` on `[stepOut, ∞)`, `4|τ| < stepIn < stepOut < 1/4`,
so the step happens inside the pure neck):

* `neckU`: the nonvanishing function `exp(2πi λ(|z|))` on the neck, `1` on the exterior
  (well defined: on the overlaps `λ(|z|) ∈ {0, 1}`); `neckFn` packages it;
* **`neckForm := (1/2π) Im(du/u)`**, which is `dλ(|z|)` in the neck chart
  (`neckForm_coeff_inr`) and `0` in every exterior chart (`neckForm_coeff_inl`).

Proved:
* `neckForm_isClosedForm`; `neckForm_chainPeriod_mem` (integral periods on every chart loop);
* `neckForm_exterior`: zero periods on exterior chains (in particular on the pushed old loops);
* `neckForm_newLoop`: period `1` on every new B-loop (`IsNewLoop`: exterior segments, then one
  neck segment from `|z| > 1/4` to `|τ/z| > 1/4`, i.e. crossing the neck inwards);
* **`neckForm_pd`**: `∫ β ∧ η = ∫_core β` for every closed `C^∞` form `β` and every smooth chart
  partition (`integral_cw_radial`, with the core circle counter-clockwise in the neck chart).

Sign check (against the dual-basis endgame): with the core `t ↦ R e^{2πit}` and the neck crossing
of `bNew` running from `|z| = r > 1/4` inwards to `|z| = |τ|/r`, `λ` increases from `0` to `1`
along `bNew`, and `∫ β ∧ dλ = −∫ λ'(r) (∮_{|z|=r} β) dr = ∮_core β` — the sign required by
`FibreDualData.η_pd`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Theta.ChordLoop ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Differentials
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.TowerGlue

universe u

/-! ### The radial step in the pure neck -/

section Step

variable (τ : Parameter)

/-- Inner radius of the step. -/
def stepIn : ℝ := bandC τ - bandW τ / 2

/-- Outer radius of the step. -/
def stepOut : ℝ := bandC τ + bandW τ / 2

theorem lowR_lt_stepIn : lowR τ < stepIn τ := by
  have := bandC_sub τ; have := bandW_pos τ; unfold stepIn; linarith

theorem stepIn_lt_stepOut : stepIn τ < stepOut τ := by
  have := bandW_pos τ; unfold stepIn stepOut; linarith

theorem stepOut_lt_quarter : stepOut τ < 1 / 4 := by
  have := bandC_add τ; have := bandW_pos τ; unfold stepOut; linarith

theorem norm_le_lowR : ‖τ.value‖ ≤ lowR τ := by
  unfold lowR; linarith [norm_nonneg τ.value]

theorem stepIn_pos : 0 < stepIn τ := by
  linarith [lowR_lt_stepIn τ, lowR_nonneg τ]

/-- The bump on `ℝ` whose restriction to `[0, ∞)` is the radial step. -/
def stepBump : ContDiffBump (0 : ℝ) :=
  ⟨stepIn τ, stepOut τ, stepIn_pos τ, stepIn_lt_stepOut τ⟩

/-- The radial step `λ`: `1` on `[0, stepIn]`, `0` on `[stepOut, ∞)`. -/
def stepB (t : ℝ) : ℝ := stepBump τ t

theorem stepB_contDiff : ContDiff ℝ ∞ (stepB τ) := (stepBump τ).contDiff

theorem stepB_one {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ stepIn τ) : stepB τ t = 1 :=
  (stepBump τ).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h)

theorem stepB_zero {t : ℝ} (h : stepOut τ ≤ t) : stepB τ t = 0 :=
  (stepBump τ).zero_of_le_dist (by
    have h0 : 0 ≤ t := (stepIn_pos τ).le.trans ((stepIn_lt_stepOut τ).le.trans h)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h)

/-- `t ↦ t • i` as a real-linear map `ℝ → ℂ`. -/
def lineI : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I

theorem lineI_apply (t : ℝ) : lineI t = (t : ℂ) * I := by
  simp [lineI, Complex.real_smul]

/-- The phase `exp(2πi λ(t))`. -/
def stepPhase (t : ℝ) : ℂ := cexp (lineI (2 * Real.pi * stepB τ t))

theorem stepPhase_eq_one {t : ℝ} (ht : 1 / 4 < t ∨ (0 ≤ t ∧ t < lowR τ)) :
    stepPhase τ t = 1 := by
  rcases ht with ht | ⟨h0, ht⟩
  · rw [stepPhase, stepB_zero τ (by linarith [stepOut_lt_quarter τ])]
    simp
  · rw [stepPhase, stepB_one τ h0 (by linarith [lowR_lt_stepIn τ]), lineI_apply]
    push_cast
    rw [mul_one, exp_two_pi_mul_I]

end Step

/-! ### The neck function on the fibre -/

section Fibre

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {τ : Parameter}
  {hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X}
  {hfirst : R.first ∈ complexGroupoid.maximalAtlas X}
  {hsecond : R.second ∈ complexGroupoid.maximalAtlas X}

/-- **Identified points lie off the pure neck**: an exterior point that is a neck point `z` has
`|z| > 1/4` (first overlap) or `|z| < 4|τ|` (second overlap). -/
theorem ext_eq_neck_norm {x : R.exterior} {z : τ.neck}
    (h : exteriorInclusion R τ x = neckInclusion R τ z) :
    1 / 4 < ‖(z : ℂ)‖ ∨ ‖(z : ℂ)‖ < lowR τ := by
  obtain ⟨hs, he⟩ := (OpenGluing.left_eq_right (overlap R τ) x z).mp h
  rw [overlap_source] at hs
  rcases hs with hb | hb
  · left
    have hxs := firstBranch_source R τ x hb
    have hz : (z : ℂ) = R.first x := by
      rw [← he, overlap_first R τ x hb, firstBranch_apply R τ x hb]
    rw [hz]
    exact R.exterior_norm_first x hxs.1
  · right
    have hxs := secondBranch_source R τ x hb
    have hz : (z : ℂ) = τ.value / R.second x := by
      rw [← he, overlap_second R τ x hb, secondBranch_apply R τ x hb]
    have hq := R.exterior_norm_second x hxs.1
    have hτ : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
    rw [hz, norm_div, lowR, div_lt_iff₀ (by linarith)]
    nlinarith

variable (R τ) in
open scoped Classical in
/-- The phase function `exp(2πi λ(|z|))` on the neck, `1` elsewhere. -/
def neckU (p : Fiber R τ) : ℂ :=
  if h : ∃ z, neckInclusion R τ z = p then stepPhase τ ‖(h.choose : ℂ)‖ else 1

theorem neckU_neck (z : τ.neck) : neckU R τ (neckInclusion R τ z) = stepPhase τ ‖(z : ℂ)‖ := by
  have h : ∃ z', neckInclusion R τ z' = neckInclusion R τ z := ⟨z, rfl⟩
  rw [neckU, dif_pos h, (neck_openEmbedding R τ).injective h.choose_spec]

theorem neckU_ext (x : R.exterior) : neckU R τ (exteriorInclusion R τ x) = 1 := by
  unfold neckU
  split_ifs with h
  · apply stepPhase_eq_one
    rcases ext_eq_neck_norm h.choose_spec.symm with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨norm_nonneg _, h1⟩
  · rfl

theorem stepPhase_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun z : ℂ => stepPhase τ ‖z‖)
      (stepPhase τ ‖z‖ • lineI.comp ((2 * Real.pi) • fderiv ℝ (radial (stepB τ)) z)) z := by
  have hb : ContDiff ℝ 1 (stepB τ) := (stepB_contDiff τ).of_le (by simp)
  have hg : HasFDerivAt (fun z => 2 * Real.pi * radial (stepB τ) z)
      ((2 * Real.pi) • fderiv ℝ (radial (stepB τ)) z) z :=
    (radial_hasFDerivAt hb hz).const_mul (2 * Real.pi)
  exact (lineI.hasFDerivAt.comp z hg).cexp

variable (R τ S hcharts hfirst hsecond) in
/-- The phase function as a nonvanishing `C^∞` function of the fibre atlas. -/
def neckFn : NonvanishingFn (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) where
  u := neckU R τ
  smooth := by
    rintro (i | j) w hw
    · have : (neckU R τ ∘ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
          (Sum.inl i)).symm) = fun _ => 1 := by
        funext w'
        simp only [Function.comp_apply, fib_inl_symm, neckU_ext]
      rw [this]
      exact contDiffAt_const
    · cases j
      rw [fib_inr_target] at hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hw.1)
      have hev : (neckU R τ ∘ ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
          (Sum.inr ())).symm) =ᶠ[𝓝 w] fun z => stepPhase τ ‖z‖ := by
        filter_upwards [τ.neck.isOpen.mem_nhds hw] with w' hw'
        simp only [Function.comp_apply, fib_inr_symm hw', neckU_neck]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hn : ContDiffAt ℝ ∞ (fun z : ℂ => 2 * Real.pi * stepB τ ‖z‖) w :=
        contDiffAt_const.mul ((stepB_contDiff τ).contDiffAt.comp w (contDiffAt_norm ℝ hw0))
      exact (lineI.contDiff.contDiffAt.comp w hn).cexp
  ne_zero p := by
    unfold neckU
    split_ifs
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero

variable (R τ S hcharts hfirst hsecond) in
/-- **The neck form `η = (1/2π) Im(du/u) = dλ(|z|)`.** -/
def neckForm : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond) :=
  (neckFn S R τ hcharts hfirst hsecond).argForm

theorem neckForm_coeff_inl (i : (openAtlas S R.exterior R.exterior_nonempty).ι) (w : ℂ) :
    (neckForm S R τ hcharts hfirst hsecond).coeff (Sum.inl i) w = 0 := by
  have hG : (neckFn S R τ hcharts hfirst hsecond).G (Sum.inl i) = fun _ => 1 := by
    funext w'
    change neckU R τ (((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inl i)).symm w') = 1
    rw [fib_inl_symm, neckU_ext]
  change (2 * Real.pi)⁻¹ • imCov ((neckFn S R τ hcharts hfirst hsecond).Lc (Sum.inl i) w) = 0
  rw [NonvanishingFn.Lc, hG]
  simp

theorem neckForm_coeff_of_ne (a : (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).ι)
    (ha : a ≠ Sum.inr ()) (w : ℂ) :
    (neckForm S R τ hcharts hfirst hsecond).coeff a w = 0 := by
  rcases a with i | j
  · exact neckForm_coeff_inl i w
  · cases j; exact absurd rfl ha

theorem neckForm_coeff_inr {z : ℂ} (hz : z ∈ (τ.neck : Set ℂ)) :
    (neckForm S R τ hcharts hfirst hsecond).coeff (Sum.inr ()) z =
      fderiv ℝ (radial (stepB τ)) z := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz.1)
  have hev : (neckFn S R τ hcharts hfirst hsecond).G (Sum.inr ()) =ᶠ[𝓝 z]
      fun z => stepPhase τ ‖z‖ := by
    filter_upwards [τ.neck.isOpen.mem_nhds hz] with w' hw'
    change neckU R τ (((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
      (Sum.inr ())).symm w') = _
    rw [fib_inr_symm hw', neckU_neck]
  have hGz : (neckFn S R τ hcharts hfirst hsecond).G (Sum.inr ()) z = stepPhase τ ‖z‖ :=
    hev.self_of_nhds
  change (2 * Real.pi)⁻¹ • imCov ((neckFn S R τ hcharts hfirst hsecond).Lc (Sum.inr ()) z) = _
  have hne : stepPhase τ ‖z‖ ≠ 0 := Complex.exp_ne_zero _
  rw [NonvanishingFn.Lc, hev.fderiv_eq, (stepPhase_hasFDerivAt hz0).fderiv, hGz, smul_smul,
    inv_mul_cancel₀ hne, one_smul]
  ext v
  simp only [imCov, ContinuousLinearMap.smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, lineI_apply, smul_eq_mul, imCLM_apply]
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
  field_simp

theorem neckForm_isClosedForm : (neckForm S R τ hcharts hfirst hsecond).IsClosedForm :=
  NonvanishingFn.argForm_isClosedForm _

/-- **Integral periods.** -/
theorem neckForm_chainPeriod_mem
    (δ : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) :
    ∃ n : ℤ, (neckForm S R τ hcharts hfirst hsecond).chainPeriod δ.chain = n :=
  NonvanishingFn.argForm_chainPeriod_mem _ δ

/-- **Zero periods on exterior chains** (e.g. the pushed old loops). -/
theorem neckForm_exterior {n : ℕ}
    (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n) :
    (neckForm S R τ hcharts hfirst hsecond).chainPeriod
      (exteriorChartChain τ hcharts hfirst hsecond C) = 0 := by
  unfold SmoothRealForm.chainPeriod
  refine Finset.sum_eq_zero fun k _ => ?_
  change ∫ t in (0 : ℝ)..1, (neckForm S R τ hcharts hfirst hsecond).coeff (Sum.inl (C.index k))
    (C.curve k t) (deriv (C.curve k) t) = 0
  simp [neckForm_coeff_inl]

theorem stepB_eq_zero_of_quarter_lt {z : ℂ} (h : 1 / 4 < ‖z‖) : radial (stepB τ) z = 0 :=
  stepB_zero τ (by linarith [stepOut_lt_quarter τ])

theorem stepB_eq_one_of_lt_lowR {z : ℂ} (h : ‖z‖ < lowR τ) : radial (stepB τ) z = 1 :=
  stepB_one τ (norm_nonneg _) (by linarith [lowR_lt_stepIn τ])

/-- **Period `1` on a new B-loop.** -/
theorem neckForm_newLoop (b : ChartLoop (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hb : IsNewLoop b) : (neckForm S R τ hcharts hfirst hsecond).chainPeriod b.chain = 1 := by
  unfold SmoothRealForm.chainPeriod
  rw [Fin.sum_univ_castSucc]
  have h0 : ∑ k : Fin b.len, ∫ t in (0 : ℝ)..1,
      (neckForm S R τ hcharts hfirst hsecond).coeff (b.chain.index k.castSucc)
        (b.chain.curve k.castSucc t) (deriv (b.chain.curve k.castSucc) t) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨i, hi⟩ := hb.exterior k
    rw [hi]
    simp [neckForm_coeff_inl]
  rw [h0, zero_add]
  have hmemL := b.chain.mem (Fin.last b.len)
  rw [hb.neck, fib_inr_target] at hmemL
  have hb1 : ContDiff ℝ 1 (stepB τ) := (stepB_contDiff τ).of_le (by simp)
  have hc : ContinuousOn ((neckForm S R τ hcharts hfirst hsecond).coeff (Sum.inr ()))
      (τ.neck : Set ℂ) := by
    have := ((neckForm S R τ hcharts hfirst hsecond).smooth (Sum.inr ())).continuousOn
    rwa [fib_inr_target] at this
  rw [hb.neck, segment_ftc hc (b.chain.smooth _) hmemL (F := radial (stepB τ)) (fun t ht => by
    have hzt := hmemL ht
    rw [neckForm_coeff_inr hzt]
    exact radial_hasFDerivAt hb1 (norm_pos_iff.mp ((norm_nonneg _).trans_lt hzt.1)))]
  have hz1 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have hz1' : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have hne : b.chain.curve (Fin.last b.len) 1 ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hmemL hz1').1)
  have hinner : ‖b.chain.curve (Fin.last b.len) 1‖ < lowR τ := by
    have h := hb.finish_inner
    have hτ : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
    have hn : 0 < ‖b.chain.curve (Fin.last b.len) 1‖ := norm_pos_iff.mpr hne
    rw [norm_div, lt_div_iff₀ hn] at h
    unfold lowR
    linarith
  rw [stepB_eq_one_of_lt_lowR hinner, stepB_eq_zero_of_quarter_lt hb.start_outer]
  norm_num

/-! ### Poincaré duality of the neck form with the core -/

/-- Points of the closed pure neck `4|τ| ≤ |z| ≤ 1/4` lie in no exterior chart. -/
theorem neck_notMem_inl_source {z : τ.neck} (h₁ : lowR τ ≤ ‖(z : ℂ)‖) (h₂ : ‖(z : ℂ)‖ ≤ 1 / 4)
    (i : (openAtlas S R.exterior R.exterior_nonempty).ι) : neckInclusion R τ z ∉
      ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).source := by
  intro hm
  have hs : ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inl i)).source =
      exteriorInclusion R τ '' ((openAtlas S R.exterior R.exterior_nonempty).chart i).source :=
    OpenPartialHomeomorph.lift_openEmbedding_source _ (exterior_openEmbedding R τ)
  rw [hs] at hm
  obtain ⟨x, -, hx⟩ := hm
  rcases ext_eq_neck_norm hx with h | h <;> linarith

/-- On the closed pure neck the neck chart carries the whole partition of unity. -/
theorem partition_inr_eq_one
    (P : ChartPartition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    {z : τ.neck} (h₁ : lowR τ ≤ ‖(z : ℂ)‖) (h₂ : ‖(z : ℂ)‖ ≤ 1 / 4) :
    P.toPartitionOfUnity (Sum.inr ()) (neckInclusion R τ z) = 1 := by
  have hsum := P.toPartitionOfUnity.sum_eq_one (mem_univ (neckInclusion R τ z))
  refine (finsum_eq_single (fun i => P.toPartitionOfUnity i (neckInclusion R τ z)) (Sum.inr ())
    ?_).symm.trans hsum
  · rintro (i | j) hne
    · exact image_eq_zero_of_notMem_tsupport fun hh =>
        neck_notMem_inl_source h₁ h₂ i (P.subordinate (Sum.inl i) hh)
    · cases j; exact absurd rfl hne

/-- The period of a form on the core circle, in the neck chart. -/
theorem chainPeriod_coreChartChain
    (β : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond)) :
    β.chainPeriod (coreChartChain R τ S hcharts hfirst hsecond) =
      ∫ t in (0 : ℝ)..1, β.coeff (Sum.inr ()) (circ τ.coreRadius t)
        (circ τ.coreRadius t * ((2 * Real.pi : ℝ) * I)) := by
  unfold SmoothRealForm.chainPeriod
  rw [Fin.sum_univ_one]
  refine intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun t _ => ?_
  change β.coeff (Sum.inr ()) (corePoint τ t) (deriv (corePoint τ) t) = _
  rw [corePoint_deriv, corePoint_eq]
  rfl

/-- **N9: the neck form is Poincaré dual to the core**: `∫ β ∧ η = ∫_core β` for every closed
`C^∞` real form `β` and every smooth chart partition. -/
theorem neckForm_pd
    (P : SmoothChartPartition (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (β : SmoothRealForm (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond))
    (hβ : β.IsClosedForm) :
    formWedge _ P.toChartPartition β (neckForm S R τ hcharts hfirst hsecond) =
      β.chainPeriod (coreChartChain R τ S hcharts hfirst hsecond) := by
  have hb1 : ContDiff ℝ 1 (stepB τ) := (stepB_contDiff τ).of_le (by simp)
  letI := (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).fintype
  set a₀ : (plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).ι := Sum.inr ()
  unfold formWedge
  refine Eq.trans (Finset.sum_eq_single a₀ ?_ ?_) ?_
  rotate_left 2
  · have hT : ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
        (Sum.inr ())).target = annulus ‖τ.value‖ 1 := fib_inr_target
    rw [hT]
    have hpt : ∀ z ∈ annulus ‖τ.value‖ 1,
        P.toPartitionOfUnity (Sum.inr ())
            (((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm z) *
          cw (β.coeff (Sum.inr ()) z) ((neckForm S R τ hcharts hfirst hsecond).coeff (Sum.inr ()) z) =
        cw (β.coeff (Sum.inr ()) z) (fderiv ℝ (radial (stepB τ)) z) := by
      intro z hz
      rw [neckForm_coeff_inr hz]
      by_cases hband : stepIn τ ≤ ‖z‖ ∧ ‖z‖ ≤ stepOut τ
      · rw [fib_inr_symm hz, partition_inr_eq_one P.toChartPartition (z := ⟨z, hz⟩)
          (by linarith [lowR_lt_stepIn τ, hband.1])
          (by linarith [stepOut_lt_quarter τ, hband.2]), one_mul]
      · have h0 : fderiv ℝ (radial (stepB τ)) z = 0 := by
          rcases not_and_or.mp hband with h | h
          · push_neg at h
            apply fderiv_radial_eq_zero_of_eventually (c := 1)
            filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with w hw
            exact stepB_one τ (norm_nonneg w) hw.le
          · push_neg at h
            apply fderiv_radial_eq_zero_of_eventually (c := 0)
            filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with w hw
            exact stepB_zero τ hw.le
        simp [h0, cw]
    rw [setIntegral_congr_fun (isOpen_annulus _ _).measurableSet hpt, chainPeriod_coreChartChain]
    have hsm : ContDiffOn ℝ ∞ (β.coeff (Sum.inr ())) (annulus ‖τ.value‖ 1) := hT ▸ β.smooth _
    exact integral_cw_radial (norm_pos_iff.mpr τ.nonzero) (hsm.differentiableOn (by simp))
      (fun z hz u v => hβ (Sum.inr ()) z (hT ▸ hz) u v) hb1
      (by linarith [norm_le_lowR τ, lowR_lt_stepIn τ])
      (by linarith [stepOut_lt_quarter τ])
      (fun t h0 h => stepB_one τ h0 h) (fun t h => stepB_zero τ h)
      ⟨τ.norm_lt_coreRadius, by linarith [τ.coreRadius_lt_quarter]⟩
  · intro a _ hne
    refine (setIntegral_congr_fun
      ((plumbingDifferentialAtlas R τ S hcharts hfirst hsecond).chart
        a).open_target.measurableSet fun z _ => ?_).trans (integral_zero _ _)
    simp [neckForm_coeff_of_ne a hne, cw]
  · intro h; exact absurd (Finset.mem_univ a₀) h

end Fibre

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
