module

public import RequestProject.Jorgenson.Gluing.CappedDensityVa
public import RequestProject.Jorgenson.Gluing.CappedSplitLocal

/-!
# Capped density, part 2: chart functions on an annulus as cylinder triples (T5, capped side)

For a smooth chart function `F : ℂ → ℂ` and radii `0 < a ≤ r`, `cfSub hF a r` is the shifted NS
cylinder frame triple `t ↦ cylFrame ½ F (t + log a)` in `cylSub ½ (log r − log a)` (the annulus
`a ≤ |z| ≤ r` as the cylinder `[0, L]`). Here:

* the **flat energy identities** `cf_dbar_eq`, `cf_mass_eq`: the cylinder energies are the chart
  integrals `∫_{a<|z|≤r} |z| |∂̄F|²` and `∫_{a<|z|≤r} |z|⁻¹ |F|²`;
* the **traces** `trace0_cfSub` (vanishing if `F = 0` on `|z| = a`) and `traceL_cfSub` (the cap
  trace `capTrace r F` at `|z| = r`), hence `norm_γD_cfSub` ;
* the **weighted comparison** `wPair_dbar_le`, `wPair_mass_le`: for `F` vanishing on a disk
  `|z| < a'`, `a < a'`, the weighted disk energies `∫_{|z|<r} w |∂̄F|²`, `∫_{|z|<r} w |F|²` are
  bounded by the flat annulus energies (weights `W/a` and `W r`, `W ≥ sup w`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

/-! ### The triple of a chart function -/

section Triple

/-- The shifted NS cylinder frame triple of a chart function. -/
def cfTriple (c : ℝ) (F : ℂ → ℂ) : CylTriple :=
  (fun t θ => cylFrame (1 / 2) F (t + c) θ, fun t θ => cylFrameS (1 / 2) F (t + c) θ,
    fun t θ => cylFrameθ (1 / 2) F (t + c) θ)

variable {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)

include hF in
theorem cfTriple_mem (c L : ℝ) (hL : 0 ≤ L) : cfTriple c F ∈ cylSub (1 / 2) L := by
  have h := (cylinderC1_cylFrame (1 / 2) isOpen_univ (hF.of_le (by simp)).contDiffOn
    (a := c - 1) (b := c + L + 1) fun _ _ _ => mem_univ _).shift c
  exact mem_cylSub_iff.mpr ⟨c - 1 - c, c + L + 1 - c, by linarith, by linarith, by linarith,
    by linarith, h⟩

/-- The annulus `a ≤ |z| ≤ r` section of a smooth chart function. -/
def cfSub (a r : ℝ) (har : a ≤ r) (ha : 0 < a) :
    cylSub (1 / 2) (Real.log r - Real.log a) :=
  ⟨cfTriple (Real.log a) F, cfTriple_mem hF _ _
    (sub_nonneg.mpr (Real.log_le_log ha har))⟩

theorem cfSub_coe (a r : ℝ) (har : a ≤ r) (ha : 0 < a) :
    ((cfSub hF a r har ha : cylSub (1 / 2) _) : CylTriple) = cfTriple (Real.log a) F := rfl

theorem exp_half_sq' (s : ℝ) : Real.exp (1 / 2 * s) ^ 2 = Real.exp s := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

variable {a r : ℝ} (ha : 0 < a) (har : a ≤ r)

include hF ha har in
/-- **Flat ∂̄-energy identity** on the annulus `a < |z| ≤ r`. -/
theorem cf_dbar_eq :
    1 / 4 * rectPair (Real.log r - Real.log a) (dbarField (cfTriple (Real.log a) F))
        (dbarField (cfTriple (Real.log a) F)) =
      ∫ z, (annRegion a r).indicator (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) z := by
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrameS (1 / 2) F s θ + Complex.I *
    cylFrameθ (1 / 2) F s θ‖ ^ 2 with hk
  rw [integral_annRegion_cyl (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) ha har
    (show Continuous (fun z : ℂ => ‖z‖ * ‖localDbar F z‖ ^ 2) from
      continuous_norm.mul ((continuous_localDbar hF).norm.pow 2)).continuousOn]
  have hR : (fun s => ∫ θ in -π..π, Real.exp s ^ 2 *
      ((fun z : ℂ => ‖z‖ * ‖localDbar F z‖ ^ 2) (cyl s θ))) = fun s => 1 / 4 * k s := by
    funext s
    rw [hk, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hd : DifferentiableAt ℝ F (cyl s θ) := (hF.differentiable (by simp)) _
    have hs : HasDerivAt (fun s => cylFrame (1 / 2) F s θ) (cylFrameS (1 / 2) F s θ) s :=
      hasDerivAt_cylFrame_s hd
    have hθ : HasDerivAt (fun θ => cylFrame (1 / 2) F s θ) (cylFrameθ (1 / 2) F s θ) θ :=
      hasDerivAt_cylFrame_θ hd
    dsimp only
    rw [norm_sq_cylFrame_dbar hd hs hθ, norm_cyl, exp_half_sq']
    ring
  rw [hR, integral_const_mul, rectPair_self]
  congr 1
  have hL : (fun s => ∫ θ in -π..π, ‖dbarField (cfTriple (Real.log a) F) s θ‖ ^ 2) =
      fun s => k (s + Real.log a) := rfl
  rw [hL, setIntegral_Ioc_shift k _ (sub_nonneg.mpr (Real.log_le_log ha har)), sub_add_cancel]

include hF ha har in
/-- **Flat `L²` identity** on the annulus `a < |z| ≤ r`. -/
theorem cf_mass_eq :
    rectPair (Real.log r - Real.log a) (cfTriple (Real.log a) F).1 (cfTriple (Real.log a) F).1 =
      ∫ z, (annRegion a r).indicator (fun z => ‖z‖⁻¹ * ‖F z‖ ^ 2) z := by
  set k : ℝ → ℝ := fun s => ∫ θ in -π..π, ‖cylFrame (1 / 2) F s θ‖ ^ 2 with hk
  have hc : ContinuousOn (fun z : ℂ => ‖z‖⁻¹ * ‖F z‖ ^ 2) (closedAnnRegion a r) :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (ha.trans_le hz.1).ne').mul
      (hF.continuous.norm.pow 2).continuousOn
  rw [integral_annRegion_cyl _ ha har hc]
  have hR : (fun s => ∫ θ in -π..π, Real.exp s ^ 2 *
      ((fun z : ℂ => ‖z‖⁻¹ * ‖F z‖ ^ 2) (cyl s θ))) = k := by
    funext s
    rw [hk]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only
    rw [norm_sq_cylFrame, norm_cyl, exp_half_sq']
    have := Real.exp_pos s
    field_simp
  rw [hR, rectPair_self]
  have hL : (fun s => ∫ θ in -π..π, ‖(cfTriple (Real.log a) F).1 s θ‖ ^ 2) =
      fun s => k (s + Real.log a) := rfl
  rw [hL, setIntegral_Ioc_shift k _ (sub_nonneg.mpr (Real.log_le_log ha har)), sub_add_cancel]

include hF ha har in
theorem qVa_cfSub :
    qVa (1 / 2) _ (ΦVa _ _ (cfSub hF a r har ha)) (ΦVa _ _ (cfSub hF a r har ha)) =
      ∫ z, (annRegion a r).indicator (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) z := by
  rw [qVa_ΦVa]; exact cf_dbar_eq hF ha har

include hF ha har in
theorem mVa_cfSub :
    mVa (1 / 2) _ (ΦVa _ _ (cfSub hF a r har ha)) (ΦVa _ _ (cfSub hF a r har ha)) =
      ∫ z, (annRegion a r).indicator (fun z => ‖z‖⁻¹ * ‖F z‖ ^ 2) z := by
  rw [mVa_ΦVa, one_mul]; exact cf_mass_eq hF ha har

end Triple

/-! ### Traces -/

section Traces

theorem circleCoeff_congr {r : ℝ} {F G : ℂ → ℂ} (h : ∀ θ, F (cyl (Real.log r) θ) = G (cyl (Real.log r) θ))
    (n : ℤ) : circleCoeff r F n = circleCoeff r G n := by
  unfold circleCoeff
  congr 1
  funext θ
  exact h θ

theorem norm_cyl_log {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖cyl (Real.log r) θ‖ = r := by
  rw [norm_cyl, Real.exp_log hr]

variable {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {a r : ℝ} (ha : 0 < a) (har : a ≤ r)

theorem trace0_cfSub (h0 : ∀ z, ‖z‖ = a → F z = 0) : trace0 (cfSub hF a r har ha) = 0 := by
  refine lp.ext (funext fun n => ?_)
  change traceSeq (1 / 2) (cfTriple (Real.log a) F).1 0 n = 0
  rw [traceSeq]
  change _ * cylMode (1 / 2) (cylFrame (1 / 2) F) n (0 + Real.log a) = 0
  rw [cylMode_cylFrame, zero_add, Real.exp_log ha,
    circleCoeff_congr (G := fun _ => 0) (fun θ => h0 _ (norm_cyl_log ha θ)) n]
  simp [circleCoeff, fourierCoeffOn_zero_fun]

theorem traceL_cfSub (hr : 0 < r) : traceL (cfSub hF a r har ha) = capTrace hr F hF := by
  refine lp.ext (funext fun n => ?_)
  change traceSeq (1 / 2) (cfTriple (Real.log a) F).1 (Real.log r - Real.log a) n =
    capCoord r F n
  rw [traceSeq]
  change _ * cylMode (1 / 2) (cylFrame (1 / 2) F) n (Real.log r - Real.log a + Real.log a) = _
  rw [cylMode_cylFrame, sub_add_cancel, Real.exp_log hr, capCoord, capFactor,
    Real.rpow_def_of_pos hr]
  push_cast
  ring_nf

theorem norm_γD_cfSub (hr : 0 < r) (h0 : ∀ z, ‖z‖ = a → F z = 0) :
    ‖γD (1 / 2) _ (cfSub hF a r har ha)‖ = ‖capTrace hr F hF‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (γD (1 / 2) _ (cfSub hF a r har ha))
  have h1 : ‖(γD (1 / 2) _ (cfSub hF a r har ha)).fst‖ = 0 := by
    change ‖trace0 (cfSub hF a r har ha)‖ = 0
    rw [trace0_cfSub hF ha har h0, norm_zero]
  have h2 : ‖(γD (1 / 2) _ (cfSub hF a r har ha)).snd‖ = ‖capTrace hr F hF‖ := by
    change ‖traceL (cfSub hF a r har ha)‖ = _
    rw [traceL_cfSub hF ha har hr]
  rw [h1, h2] at h
  have : ‖γD (1 / 2) _ (cfSub hF a r har ha)‖ ^ 2 = ‖capTrace hr F hF‖ ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

end Traces

/-! ### Weighted comparison -/

section Compare

theorem isCompact_closedAnnRegion (a r : ℝ) : IsCompact (closedAnnRegion a r) :=
  (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2

theorem localDbar_eq_zero_of_eventually {F : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] fun _ => 0) :
    localDbar F z = 0 := by
  rw [localDbar, h.fderiv_eq]
  simp

theorem annRegion_subset_closedBall (a r : ℝ) : annRegion a r ⊆ closedBall (0 : ℂ) r :=
  fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2

variable {w : ℂ → ℝ} (hw : Continuous w) {a a' r W : ℝ} (hW0 : 0 ≤ W)
  (hW : ∀ z ∈ closedBall (0 : ℂ) r, w z ≤ W) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
  (ha : 0 < a) (haa : a < a') (hF0 : ∀ z, ‖z‖ < a' → F z = 0)

include hF0 haa in
theorem eventually_zero_of_le {z : ℂ} (hz : ‖z‖ ≤ a) : F =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) a' by
    rw [mem_ball, dist_zero_right]; linarith)] with y hy
  exact hF0 y (by rwa [mem_ball, dist_zero_right] at hy)

include hw hW0 hW hF ha haa hF0 in
/-- **Weighted disk ∂̄-energy ≤ flat annulus ∂̄-energy** for `F` vanishing on `|z| < a'`. -/
theorem wPair_dbar_le :
    wPair w r (localDbar F) (localDbar F) ≤
      W / a * ∫ z, (annRegion a r).indicator (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) z := by
  have hd := continuous_localDbar hF
  unfold wPair
  rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
  refine integral_mono ((integrableOn_wPair hw hd hd).integrable_indicator measurableSet_ball)
    ((((continuous_norm.mul (hd.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r)).mono_set (annRegion_subset_closedBall a r)
      ).integrable_indicator (measurableSet_annRegion a r) |>.const_mul _) fun z => ?_
  have hnn : 0 ≤ W / a * (annRegion a r).indicator (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) z :=
    mul_nonneg (div_nonneg hW0 ha.le) (indicator_nonneg (fun _ _ => by positivity) _)
  dsimp only
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hz, real_inner_self_eq_norm_sq]
    by_cases hza : ‖z‖ ≤ a
    · rw [localDbar_eq_zero_of_eventually (eventually_zero_of_le haa hF0 hza), norm_zero]
      simpa using hnn
    · push_neg at hza
      have hzr : ‖z‖ ≤ r := by rw [mem_ball, dist_zero_right] at hz; exact hz.le
      rw [indicator_of_mem (show z ∈ annRegion a r from ⟨hza, hzr⟩)]
      have hwz : w z ≤ W / a * ‖z‖ := by
        have h1 := hW z (ball_subset_closedBall hz)
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      calc w z * ‖localDbar F z‖ ^ 2 ≤ (W / a * ‖z‖) * ‖localDbar F z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hwz (sq_nonneg _)
        _ = _ := by ring
  · rw [indicator_of_notMem hz]; exact hnn

include hw hW0 hW hF ha haa hF0 in
/-- **Weighted disk mass ≤ flat annulus mass** for `F` vanishing on `|z| < a'`. -/
theorem wPair_mass_le (har : a ≤ r) :
    wPair w r F F ≤ W * r * ∫ z, (annRegion a r).indicator (fun z => ‖z‖⁻¹ * ‖F z‖ ^ 2) z := by
  have hc : ContinuousOn (fun z : ℂ => ‖z‖⁻¹ * ‖F z‖ ^ 2) (closedAnnRegion a r) :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (ha.trans_le hz.1).ne').mul
      (hF.continuous.norm.pow 2).continuousOn
  unfold wPair
  rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
  refine integral_mono ((integrableOn_wPair hw hF.continuous hF.continuous).integrable_indicator
      measurableSet_ball)
    (((hc.integrableOn_compact (isCompact_closedAnnRegion a r)).mono_set
      (annRegion_subset_closed a r)).integrable_indicator (measurableSet_annRegion a r)
      |>.const_mul _) fun z => ?_
  have hr0 : 0 ≤ r := ha.le.trans har
  have hnn : 0 ≤ W * r * (annRegion a r).indicator (fun z => ‖z‖⁻¹ * ‖F z‖ ^ 2) z :=
    mul_nonneg (mul_nonneg hW0 hr0) (indicator_nonneg (fun _ _ => by positivity) _)
  dsimp only
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hz, real_inner_self_eq_norm_sq]
    by_cases hza : ‖z‖ ≤ a
    · rw [hF0 z (by linarith), norm_zero]
      simpa using hnn
    · push_neg at hza
      have hzr : ‖z‖ ≤ r := by rw [mem_ball, dist_zero_right] at hz; exact hz.le
      rw [indicator_of_mem (show z ∈ annRegion a r from ⟨hza, hzr⟩)]
      have hz0 : 0 < ‖z‖ := ha.trans hza
      have hwz : w z ≤ W * r * ‖z‖⁻¹ := by
        have h1 := hW z (ball_subset_closedBall hz)
        rw [← div_eq_mul_inv, le_div_iff₀ hz0]
        nlinarith
      calc w z * ‖F z‖ ^ 2 ≤ (W * r * ‖z‖⁻¹) * ‖F z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hwz (sq_nonneg _)
        _ = _ := by ring
  · rw [indicator_of_notMem hz]; exact hnn

end Compare

end ArithCoh.Jorgenson.Gluing.CappedSplit
