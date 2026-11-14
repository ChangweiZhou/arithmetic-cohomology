module

public import RequestProject.Jorgenson.Gluing.CappedDensityLocal

/-!
# Capped density, part 4: the collar modification outside a cap disk (T5, capped side)

The chart-level step of the outside density `hDo` of a capped two-chart cut. For a disk of radius
`r` and a collar `r ≤ |z| ≤ r'` (`r' ≤ 1`) carrying continuous nonnegative weights `wq`, `wm`:

**`exists_collar_approx`**: there is `C ≥ 0` such that every smooth `F` and every `η > 0` admit a
smooth `H` with `H = F` on a disk `|z| < ρ`, `ρ > r`, `H = 0` on `|z| ≥ ρ'`, `ρ' < r'`, and
collar energy `∫_{r<|z|≤r'} wq |∂̄H|² + wm |H|² ≤ (C ‖capTrace r F‖ + η)²`.

`H = (1 − χ) F − h`: the cutoff `(1 − χ) F` (`outCutMul`, `= F` near `|z| ≤ r`, `= 0` near
`|z| = r'`) is, on the collar cylinder `cylSub ½ (log r' − log r)` (`cfSub`), an element with traces
`(capTrace r F, 0)` (`trace0_cfSub_eq`, `traceL_cfSub_zero`); `h = annTest (log r) s ψ` is the chart
function of the approximating smooth finite synthesis (`exists_smooth_finSynth_near_trace`), and
the weighted collar energies are bounded by the flat ones (`ann_dbar_le`, `ann_mass_le`).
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

/-! ### The outer cutoff -/

section Cut

/-- The radial cutoff: `0` on `|z| ≤ a`, `1` on `|z| ≥ b`. -/
def radCut (a b : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_radCut (a b : ℝ) : ContDiff ℝ ∞ (radCut a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem radCut_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℂ} (hz : ‖z‖ ≤ a) :
    radCut a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith))

theorem radCut_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖) :
    radCut a b z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by nlinarith)]; nlinarith)

/-- `(1 − χ) F`: equal to `F` on `|z| ≤ a`, zero on `|z| ≥ b`. -/
def outCutMul (a b : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := ((1 - radCut a b z : ℝ) : ℂ) * F z

theorem contDiff_outCutMul (a b : ℝ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (outCutMul a b F) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_radCut a b))).mul hF

theorem outCutMul_eq_self {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (F : ℂ → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ a) : outCutMul a b F z = F z := by
  rw [outCutMul, radCut_zero ha hab hz, sub_zero, Complex.ofReal_one, one_mul]

theorem outCutMul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (F : ℂ → ℂ) {z : ℂ}
    (hz : b ≤ ‖z‖) : outCutMul a b F z = 0 := by
  rw [outCutMul, radCut_one ha hab hz, sub_self, Complex.ofReal_zero, zero_mul]

end Cut

/-! ### Traces at the inner circle -/

section Traces

variable {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {a r : ℝ} (ha : 0 < a) (har : a ≤ r)

theorem trace0_cfSub_eq : trace0 (cfSub hF a r har ha) = capTrace ha F hF := by
  refine lp.ext (funext fun n => ?_)
  change traceSeq (1 / 2) (cfTriple (Real.log a) F).1 0 n = capCoord a F n
  rw [traceSeq]
  change _ * cylMode (1 / 2) (cylFrame (1 / 2) F) n (0 + Real.log a) = _
  rw [cylMode_cylFrame, zero_add, Real.exp_log ha, capCoord, capFactor, Real.rpow_def_of_pos ha]
  push_cast
  ring_nf

theorem traceL_cfSub_zero (h0 : ∀ z, ‖z‖ = r → F z = 0) : traceL (cfSub hF a r har ha) = 0 := by
  have hr : 0 < r := ha.trans_le har
  refine lp.ext (funext fun n => ?_)
  change traceSeq (1 / 2) (cfTriple (Real.log a) F).1 (Real.log r - Real.log a) n = 0
  rw [traceSeq]
  change _ * cylMode (1 / 2) (cylFrame (1 / 2) F) n (Real.log r - Real.log a + Real.log a) = 0
  rw [cylMode_cylFrame, sub_add_cancel, Real.exp_log hr,
    circleCoeff_congr (G := fun _ => 0) (fun θ => h0 _ (norm_cyl_log hr θ)) n]
  simp [circleCoeff, fourierCoeffOn_zero_fun]

theorem norm_γD_cfSub_inner (h0 : ∀ z, ‖z‖ = r → F z = 0) :
    ‖γD (1 / 2) _ (cfSub hF a r har ha)‖ = ‖capTrace ha F hF‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (γD (1 / 2) _ (cfSub hF a r har ha))
  have h1 : ‖(γD (1 / 2) _ (cfSub hF a r har ha)).fst‖ = ‖capTrace ha F hF‖ := by
    change ‖trace0 (cfSub hF a r har ha)‖ = _
    rw [trace0_cfSub_eq hF ha har]
  have h2 : ‖(γD (1 / 2) _ (cfSub hF a r har ha)).snd‖ = 0 := by
    change ‖traceL (cfSub hF a r har ha)‖ = 0
    rw [traceL_cfSub_zero hF ha har h0, norm_zero]
  rw [h1, h2] at h
  have : ‖γD (1 / 2) _ (cfSub hF a r har ha)‖ ^ 2 = ‖capTrace ha F hF‖ ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

end Traces

/-! ### Weighted collar energies -/

section Compare

variable {w : ℂ → ℝ} (hw : Continuous w) {a r W : ℝ} (hW0 : 0 ≤ W)
  (hW : ∀ z ∈ closedBall (0 : ℂ) r, w z ≤ W) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (ha : 0 < a)

include hw hW0 hW hF ha in
theorem ann_dbar_le :
    ∫ z, (annRegion a r).indicator (fun z => w z * ‖localDbar F z‖ ^ 2) z ≤
      W / a * ∫ z, (annRegion a r).indicator (fun z => ‖z‖ * ‖localDbar F z‖ ^ 2) z := by
  have hd := continuous_localDbar hF
  rw [← integral_const_mul]
  refine integral_mono
    ((((hw.mul (hd.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r)).mono_set (annRegion_subset_closedBall a r)
      ).integrable_indicator (measurableSet_annRegion a r))
    ((((continuous_norm.mul (hd.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r)).mono_set (annRegion_subset_closedBall a r)
      ).integrable_indicator (measurableSet_annRegion a r) |>.const_mul _) fun z => ?_
  dsimp only
  by_cases hz : z ∈ annRegion a r
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    have hwz : w z ≤ W / a * ‖z‖ := by
      have h1 := hW z (annRegion_subset_closedBall a r hz)
      have h2 : a < ‖z‖ := hz.1
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith
    calc w z * ‖localDbar F z‖ ^ 2 ≤ (W / a * ‖z‖) * ‖localDbar F z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwz (sq_nonneg _)
      _ = _ := by ring
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

include hw hW0 hW hF ha in
theorem ann_mass_le :
    ∫ z, (annRegion a r).indicator (fun z => w z * ‖F z‖ ^ 2) z ≤
      W * r * ∫ z, (annRegion a r).indicator (fun z => ‖z‖⁻¹ * ‖F z‖ ^ 2) z := by
  have hc : ContinuousOn (fun z : ℂ => ‖z‖⁻¹ * ‖F z‖ ^ 2) (closedAnnRegion a r) :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (ha.trans_le hz.1).ne').mul
      (hF.continuous.norm.pow 2).continuousOn
  rw [← integral_const_mul]
  refine integral_mono
    ((((hw.mul (hF.continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r)).mono_set (annRegion_subset_closedBall a r)
      ).integrable_indicator (measurableSet_annRegion a r))
    (((hc.integrableOn_compact (isCompact_closedAnnRegion a r)).mono_set
      (annRegion_subset_closed a r)).integrable_indicator (measurableSet_annRegion a r)
      |>.const_mul _) fun z => ?_
  dsimp only
  by_cases hz : z ∈ annRegion a r
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    have hz0 : 0 < ‖z‖ := ha.trans hz.1
    have hwz : w z ≤ W * r * ‖z‖⁻¹ := by
      have h1 := hW z (annRegion_subset_closedBall a r hz)
      have h2 : ‖z‖ ≤ r := hz.2
      rw [← div_eq_mul_inv, le_div_iff₀ hz0]
      nlinarith
    calc w z * ‖F z‖ ^ 2 ≤ (W * r * ‖z‖⁻¹) * ‖F z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwz (sq_nonneg _)
      _ = _ := by ring
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

end Compare

/-! ### The collar approximation -/

section Collar

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hcm : Continuous wm)

include hcq hcm in
/-- **The collar energy bound** from the cylinder norm of the collar triple. -/
theorem collar_energy_le {a r Wq Wm B : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hWq0 : 0 ≤ Wq) (hWq : ∀ z ∈ closedBall (0 : ℂ) r, wq z ≤ Wq)
    (hWm0 : 0 ≤ Wm) (hWm : ∀ z ∈ closedBall (0 : ℂ) r, wm z ≤ Wm)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hB : ‖ΦVa _ _ (cfSub hf a r har ha)‖ ≤ B) :
    (∫ z, (annRegion a r).indicator (fun z => wq z * ‖localDbar f z‖ ^ 2) z) +
        ∫ z, (annRegion a r).indicator (fun z => wm z * ‖f z‖ ^ 2) z ≤
      (Wq / a + Wm * r) * B ^ 2 := by
  have e1 := ann_dbar_le hcq hWq0 hWq hf ha
  have e2 := ann_mass_le hcm hWm0 hWm hf ha
  rw [← qVa_cfSub hf ha har] at e1
  rw [← mVa_cfSub hf ha har] at e2
  set u := ΦVa _ _ (cfSub hf a r har ha)
  have hu := norm_sq_Va _ _ u
  have hq0 : 0 ≤ qVa _ _ u u := by rw [qVa_apply]; exact real_inner_self_nonneg
  have hm0 : 0 ≤ mVa _ _ u u := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hγ0 := sq_nonneg ‖γVa _ _ u‖
  have hun2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hA : 0 ≤ Wq / a := by positivity
  have hM : 0 ≤ Wm * r := by have := ha.le.trans har; positivity
  calc _ ≤ Wq / a * qVa _ _ u u + Wm * r * mVa _ _ u u := add_le_add e1 e2
    _ ≤ (Wq / a + Wm * r) * ‖u‖ ^ 2 := by rw [hu]; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hun2 (add_nonneg hA hM)

theorem sqrt_bound_aux {K D t η' η : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hη' : 0 ≤ η') (hη : Real.sqrt K * η' ≤ η) :
    K * (D * t + η') ^ 2 ≤ (Real.sqrt K * D * t + η) ^ 2 := by
  have hs := Real.sqrt_nonneg K
  have e : K * (D * t + η') ^ 2 = (Real.sqrt K * D * t + Real.sqrt K * η') ^ 2 := by
    rw [show (Real.sqrt K * D * t + Real.sqrt K * η') = Real.sqrt K * (D * t + η') by ring,
      mul_pow, Real.sq_sqrt hK]
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

include hcq hcm in
/-- **The collar approximation**: a smooth `F` is modified on the collar `r ≤ |z| ≤ r'` into a
smooth `H`, equal to `F` near `|z| ≤ r`, zero near `|z| = r'`, with collar energy
`≤ (C ‖capTrace r F‖ + η)²`. -/
theorem exists_collar_approx {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (hr'1 : r' ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℂ → ℂ) (hF : ContDiff ℝ ∞ F) (η : ℝ), 0 < η →
      ∃ H : ℂ → ℂ, ContDiff ℝ ∞ H ∧ (∃ ρ, r < ρ ∧ ∀ z, ‖z‖ < ρ → H z = F z) ∧
        (∃ ρ', ρ' < r' ∧ ∀ z, ρ' ≤ ‖z‖ → H z = 0) ∧
        (∫ z, (annRegion r r').indicator (fun z => wq z * ‖localDbar H z‖ ^ 2) z) +
            ∫ z, (annRegion r r').indicator (fun z => wm z * ‖H z‖ ^ 2) z ≤
          (C * ‖capTrace hr F hF‖ + η) ^ 2 := by
  have hr' : 0 < r' := hr.trans hrr
  obtain ⟨Wq, hWq0, hWq⟩ := exists_weight_bound hcq hr'
  obtain ⟨Wm, hWm0, hWm⟩ := exists_weight_bound hcm hr'
  have hL : 0 < Real.log r' - Real.log r := sub_pos.2 (Real.log_lt_log hr hrr)
  set K := Wq / r + Wm * r' with hK
  have hK0 : 0 ≤ K := by positivity
  set D := 2 * liftConst (Real.log r' - Real.log r) with hD
  have hD0 : 0 ≤ D := by have := liftConst_nonneg (Real.log r' - Real.log r); positivity
  refine ⟨Real.sqrt K * D, by positivity, ?_⟩
  intro F hF η hη
  set a₁ := r + (r' - r) / 4 with ha₁
  set b₁ := r + (r' - r) / 2 with hb₁
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; linarith
  have hab : a₁ < b₁ := by rw [ha₁, hb₁]; linarith
  have hG := contDiff_outCutMul a₁ b₁ hF
  set η' := η / (Real.sqrt K + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨s, ψ, δ, hδ, hψs, hψ0, Y, hY, hpY⟩ :=
    exists_smooth_finSynth_near_trace hL (cfSub hG _ _ hrr.le hr) hη'0
  have hLc : Real.log r' - Real.log r + Real.log r = Real.log r' := by ring
  have hcL : Real.log r' - Real.log r + Real.log r ≤ 0 := by
    rw [hLc]; exact Real.log_nonpos hr'.le hr'1
  have hh : ContDiff ℝ ∞ (annTest (Real.log r) s ψ) := contDiff_annTest hcL hδ hψs hψ0
  have hf := hG.sub hh
  have hexpc : Real.exp (Real.log r) = r := Real.exp_log hr
  refine ⟨outCutMul a₁ b₁ F - annTest (Real.log r) s ψ, hf, ?_, ?_, ?_⟩
  · refine ⟨min a₁ (Real.exp (Real.log r + δ)), lt_min (by rw [ha₁]; linarith) ?_, fun z hz => ?_⟩
    · calc r = Real.exp (Real.log r) := hexpc.symm
        _ < _ := Real.exp_lt_exp.2 (by linarith)
    · have h1 := outCutMul_eq_self ha₁0 hab F (le_of_lt (lt_of_lt_of_le hz (min_le_left _ _)))
      have h2 : annTest (Real.log r) s ψ z = 0 := annTest_eq_zero hcL hδ.le hψ0 fun hh' => by
        linarith [hh'.1, lt_of_lt_of_le hz (min_le_right _ _)]
      simp [h1, h2]
  · refine ⟨max b₁ (Real.exp (Real.log r + (Real.log r' - Real.log r - δ))),
      max_lt (by rw [hb₁]; linarith) ?_, fun z hz => ?_⟩
    · calc _ < Real.exp (Real.log r') := Real.exp_lt_exp.2 (by linarith)
        _ = r' := Real.exp_log hr'
    · have h1 := outCutMul_eq_zero ha₁0 hab F ((le_max_left _ _).trans hz)
      have h2 : annTest (Real.log r) s ψ z = 0 := annTest_eq_zero hcL hδ.le hψ0 fun hh' => by
        linarith [hh'.2, (le_max_right _ _).trans hz]
      simp [h1, h2]
  · refine (collar_energy_le hcq hcm hr hrr.le hWq0 hWq hWm0 hWm hf
      (B := D * ‖capTrace hr F hF‖ + η') ?_).trans ?_
    · rw [ΦVa_cfSub_sub_annTest hG hrr.le hr hh Y hY]
      refine hpY.trans (le_of_eq ?_)
      have hcap : capTrace hr (outCutMul a₁ b₁ F) hG = capTrace hr F hF := by
        refine lp.ext (funext fun n => ?_)
        change capCoord r (outCutMul a₁ b₁ F) n = capCoord r F n
        unfold capCoord
        rw [circleCoeff_congr (G := F) (fun θ => outCutMul_eq_self ha₁0 hab F
          (by rw [norm_cyl_log hr θ, ha₁]; linarith)) n]
      rw [norm_γD_cfSub_inner hG hr hrr.le fun z hz => outCutMul_eq_zero ha₁0 hab F
        (by rw [hz, hb₁]; linarith), hcap, hD]
    · refine sqrt_bound_aux hK0 hD0 (norm_nonneg _) hη'0.le ?_
      rw [hη', mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg K]

end Collar

end ArithCoh.Jorgenson.Gluing.CappedSplit
