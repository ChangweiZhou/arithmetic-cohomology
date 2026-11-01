module

public import RequestProject.Jorgenson.ForwardJorgensonM0P1

/-!
# A background metric on P¹ that is flat on the two marked disks of `tateBase`

For the (2,1) pair (`PairZeroPair`) the genus-0 base is `P¹ = ProjLine` with the marked charts
`tateBase` (`z₁ = 2z` at `0`, `z₂ = 2/z` at `∞`). `MatchedMarkedDisks` asks the P¹ background
metric to agree, on the closed unit disks of the marked charts, with the background metric of the
genus-1 base, which is flat there. We construct a P¹ metric that is a *constant* multiple of
`|dzₖ|²` on both marked unit disks.

* `bumpA t = 1 − smoothTransition (t − 1)`: `= 1` for `t ≤ 1`, `= 0` for `t ≥ 2`, values in `[0,1]`;
* `diskWeight C z = C · (bumpA |z|² + bumpA |z|⁻² · |z|⁻⁴)`: smooth and positive on `ℂ`, invariant
  under the inversion law `w(z) = |z|⁻⁴ w(1/z)` (`diskWeight_transform`), and `= C` on `|z| ≤ 1/2`;
* `p1DiskMetric C hC : AtlasMetric p1Atlas.chart` (same weight in both charts, like the round
  metric `p1RoundMetric`);
* `p1DiskBaseMetric C hC : AtlasMetric (baseMetricChart (X := ProjLine))`: the same metric read
  in every chart of the maximal atlas (`AtlasMetric.rechart`, as `p1BaseMetric`);
* `p1DiskBaseMetric_first`, `p1DiskBaseMetric_second`: in both marked charts of `tateBase` the
  weight is the constant `C / 4` on the closed unit disk.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### The bump and the weight -/

/-- `1` on `(-∞, 1]`, `0` on `[2, ∞)`. -/
def bumpA (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

theorem bumpA_of_le_one {t : ℝ} (ht : t ≤ 1) : bumpA t = 1 := by
  rw [bumpA, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem bumpA_of_two_le {t : ℝ} (ht : 2 ≤ t) : bumpA t = 0 := by
  rw [bumpA, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem bumpA_nonneg (t : ℝ) : 0 ≤ bumpA t := by
  have := Real.smoothTransition.le_one (t - 1)
  unfold bumpA; linarith

theorem contDiff_bumpA : ContDiff ℝ ∞ bumpA :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The far term `bumpA |z|⁻² · |z|⁻⁴` (it vanishes on `|z|² < 1/2`). -/
def farTerm (z : ℂ) : ℝ := bumpA ((‖z‖ ^ 2)⁻¹) * ((‖z‖ ^ 2)⁻¹) ^ 2

theorem farTerm_nonneg (z : ℂ) : 0 ≤ farTerm z :=
  mul_nonneg (bumpA_nonneg _) (sq_nonneg _)

theorem farTerm_of_small {z : ℂ} (hz : ‖z‖ ^ 2 < 1 / 2) : farTerm z = 0 := by
  unfold farTerm
  by_cases h0 : ‖z‖ ^ 2 = 0
  · rw [h0]; simp
  · have hp : 0 < ‖z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    have : 2 ≤ (‖z‖ ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hp]; linarith
    rw [bumpA_of_two_le this, zero_mul]

theorem contDiff_farTerm : ContDiff ℝ ∞ farTerm := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hev : farTerm =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℝ) := by
      have hc : Continuous fun w : ℂ => ‖w‖ ^ 2 := by fun_prop
      have : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ ^ 2 < 1 / 2 :=
        hc.continuousAt.eventually (gt_mem_nhds (by simp))
      filter_upwards [this] with w hw
      exact farTerm_of_small hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
    have hne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hi : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ ^ 2)⁻¹) z := hs.inv hne
    exact (contDiff_bumpA.contDiffAt.comp z hi).mul (hi.pow 2)

/-- The P¹ weight: `C` near `0`, `C |z|⁻⁴` near `∞`. -/
def diskWeight (C : ℝ) (z : ℂ) : ℝ := C * (bumpA (‖z‖ ^ 2) + farTerm z)

theorem contDiff_diskWeight (C : ℝ) : ContDiff ℝ ∞ (diskWeight C) :=
  contDiff_const.mul ((contDiff_bumpA.comp (contDiff_norm_sq ℝ)).add contDiff_farTerm)

theorem diskWeight_pos {C : ℝ} (hC : 0 < C) (z : ℂ) : 0 < diskWeight C z := by
  unfold diskWeight
  apply mul_pos hC
  by_cases h : ‖z‖ ^ 2 ≤ 1
  · rw [bumpA_of_le_one h]; linarith [farTerm_nonneg z]
  · push_neg at h
    have hp : 0 < ‖z‖ ^ 2 := by linarith
    have hi : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
    have : 0 < farTerm z := by
      unfold farTerm
      rw [bumpA_of_le_one hi, one_mul]
      exact pow_pos (inv_pos.mpr hp) 2
    linarith [bumpA_nonneg (‖z‖ ^ 2)]

theorem diskWeight_of_le_half {C : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : diskWeight C z = C := by
  have h1 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  unfold diskWeight
  rw [bumpA_of_le_one (by linarith), farTerm_of_small (by linarith)]
  ring

theorem diskWeight_transform (C : ℝ) {z : ℂ} (hz : z ≠ 0) :
    diskWeight C z = Complex.normSq (-(z ^ 2)⁻¹) * diskWeight C z⁻¹ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs : (‖z‖ ^ 2) ≠ 0 := by positivity
  have h1 : ‖z⁻¹‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by rw [norm_inv, inv_pow]
  rw [Complex.normSq_neg, Complex.normSq_inv, Complex.normSq_eq_norm_sq, norm_pow]
  unfold diskWeight farTerm
  rw [h1, _root_.inv_inv]
  generalize ‖z‖ ^ 2 = s at *
  field_simp
  ring

/-! ### The metric on the two-chart atlas -/

/-- The metric `diskWeight C · |dz|²` in both charts of `p1Atlas`. -/
def p1DiskMetric (C : ℝ) (hC : 0 < C) : AtlasMetric p1Atlas.chart where
  cover := p1Atlas.cover
  holomorphic := p1Atlas.holo
  weight _ := diskWeight C
  smooth _ := (contDiff_diskWeight C).contDiffOn
  positive _ z _ := diskWeight_pos hC z
  transform i j z hz := by
    by_cases hij : i = j
    · subst hij
      change diskWeight C z =
        Complex.normSq (deriv (transition p1Chart i i) z) * diskWeight C (transition p1Chart i i z)
      rw [deriv_transition_same, map_one, one_mul]
      cases i
      · rw [transition_NN]
      · rw [transition_SS]
    · have hz0 : z ≠ 0 := ((mem_transition_source i j z).mp hz).resolve_left hij
      change diskWeight C z =
        Complex.normSq (deriv (transition p1Chart i j) z) * diskWeight C (transition p1Chart i j z)
      rw [deriv_transition_ne hij hz0, transition_ne_apply hij hz0]
      exact diskWeight_transform C hz0

/-- The same metric read in every chart of the maximal atlas of P¹. -/
def p1DiskBaseMetric (C : ℝ) (hC : 0 < C) : AtlasMetric (baseMetricChart (X := ProjLine)) :=
  (p1DiskMetric C hC).rechart (baseMetricChart (X := ProjLine))
    ArithCoh.Jorgenson.ForwardJorgensonM0.p1_base_union_holo
    (fun p => let ⟨s, hs⟩ := p1Atlas.cover p; ⟨⟨p1Chart s, p1Chart_mem_maximalAtlas s⟩, hs⟩)

/-! ### The weight in the marked charts -/

theorem deriv_half_mul (u : ℂ) : deriv (fun z : ℂ => 2⁻¹ * z) u = 2⁻¹ := by
  simpa using ((hasDerivAt_id u).const_mul (2⁻¹ : ℂ)).deriv

theorem normSq_half : Complex.normSq (2⁻¹ : ℂ) = 1 / 4 := by
  rw [Complex.normSq_inv]; norm_num [Complex.normSq_ofNat]

/-- In the first marked chart `z₁ = 2z` the weight is `C/4` on the closed unit disk. -/
theorem p1DiskBaseMetric_first (C : ℝ) (hC : 0 < C) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (p1DiskBaseMetric C hC).weight ⟨tateBase.first, tateBase_first_mem⟩ u = C / 4 := by
  have hzt : u ∈ tateBase.first.target := tateBase.first_disk hu
  have hsrc : tateBase.first.symm u ∈ (p1Chart false).source := by
    rw [tateBase_first_symm]
    exact mem_chartN_source.mpr (OnePoint.coe_ne_infty _)
  change (p1DiskMetric C hC).readWeight (baseMetricChart (X := ProjLine))
    ⟨tateBase.first, tateBase_first_mem⟩ u = C / 4
  rw [AtlasMetric.readWeight_eq (p1DiskMetric C hC) (baseMetricChart (X := ProjLine))
    ArithCoh.Jorgenson.ForwardJorgensonM0.p1_base_union_holo ⟨tateBase.first, tateBase_first_mem⟩ hzt false hsrc]
  have hT : (transition (Sum.elim p1Atlas.chart (baseMetricChart (X := ProjLine)))
      (.inr ⟨tateBase.first, tateBase_first_mem⟩) (.inl false) : ℂ → ℂ) =
      fun z => 2⁻¹ * z := by
    funext z
    change chartN (tateBase.first.symm z) = _
    rw [tateBase_first_symm, chartN_coe, div_eq_inv_mul]
  rw [hT, deriv_half_mul, normSq_half]
  change 1 / 4 * diskWeight C (chartN (tateBase.first.symm u)) = C / 4
  rw [tateBase_first_symm, chartN_coe, diskWeight_of_le_half]
  · ring
  · rw [norm_div]
    have : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    norm_num; linarith

/-- In the second marked chart `z₂ = 2/z` the weight is `C/4` on the closed unit disk. -/
theorem p1DiskBaseMetric_second (C : ℝ) (hC : 0 < C) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (p1DiskBaseMetric C hC).weight ⟨tateBase.second, tateBase_second_mem⟩ u = C / 4 := by
  have hzt : u ∈ tateBase.second.target := tateBase.second_disk hu
  have hsrc : tateBase.second.symm u ∈ (p1Chart true).source := by
    change chartS.symm (2⁻¹ * u) ∈ chartS.source
    exact chartS.map_target (by rw [chartS_target]; exact mem_univ _)
  change (p1DiskMetric C hC).readWeight (baseMetricChart (X := ProjLine))
    ⟨tateBase.second, tateBase_second_mem⟩ u = C / 4
  rw [AtlasMetric.readWeight_eq (p1DiskMetric C hC) (baseMetricChart (X := ProjLine))
    ArithCoh.Jorgenson.ForwardJorgensonM0.p1_base_union_holo ⟨tateBase.second, tateBase_second_mem⟩ hzt true hsrc]
  have hT : (transition (Sum.elim p1Atlas.chart (baseMetricChart (X := ProjLine)))
      (.inr ⟨tateBase.second, tateBase_second_mem⟩) (.inl true) : ℂ → ℂ) =
      fun z => 2⁻¹ * z := by
    funext z
    change chartS (chartS.symm (2⁻¹ * z)) = _
    exact chartS.right_inv (by rw [chartS_target]; exact mem_univ _)
  rw [hT, deriv_half_mul, normSq_half]
  change 1 / 4 * diskWeight C (chartS (chartS.symm (2⁻¹ * u))) = C / 4
  rw [chartS.right_inv (by rw [chartS_target]; exact mem_univ _), diskWeight_of_le_half]
  · ring
  · rw [norm_mul]
    have : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    norm_num; linarith

end ArithCoh.Jorgenson.Degeneration.PairZero
