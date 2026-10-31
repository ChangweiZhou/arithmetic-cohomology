module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRDefs
public import RequestProject.Archimedean.ComplexFibreAnalyticRRDolbeault
public import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartWirtingerCovariance

/-!
# The residue theorem on `X_σ` (reusable; theta T8 and analytic Riemann–Roch)

For a finite set `S` of points, `ComplexFibreRRPointCharts S` chooses at each `q` a frame
chart `i_q` and a closed coordinate disc `B̄(z_q, R_q)` in its target, with pairwise
disjoint physical images. `complexFibreRRCutoff q` is a smooth cutoff on `B(z_q, R_q)` equal
to `1` near `B̄(z_q, R_q / 2)`.

* `complexFibreRRTr i h`: transport of a chart function `h` (supported in the chart `i`) to a
  chart-invariant function on `X_σ`, zero outside the chart.
* `complexFibreRRCutoffSection`: for `f ∈ L(D)` with `supp D ⊆ S`, the global smooth section
  `(1 - Σ_q χ_q) f u` (`u` the unit coefficient), and `complexFibreRRCutoffSection_dbar`:
  its `∂̄` is the sum of the chart forms `-∂̄χ_q · f u`.
* **`complexFibreRR_residue_theorem`**: for every `f ∈ L(D)` and every holomorphic
  one-form `ω`, `Σ_{q ∈ S} ∫ ∂̄χ_q · f · ω = 0` in the charts `i_q`. By the local residue
  calculus (`ComplexFibreAnalyticRRLocal`), `∫ ∂̄χ_q · F = -π Res_{z_q} F` for `F` with a
  simple pole, so this is the residue theorem `Σ Res (f ω) = 0`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance analyticRRResiduePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Plane helpers -/

/-- A coordinate disc as an open set. -/
def complexFibreRRBall (z : ℂ) (r : ℝ) : Opens ℂ := ⟨Metric.ball z r, Metric.isOpen_ball⟩

theorem complexFibreRR_localDbar_congr {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    localDbar F z = localDbar G z := by
  unfold localDbar
  rw [h.fderiv_eq]

theorem complexFibreRR_localDbar_eventually_zero_of_eventuallyEq {F : ℂ → ℂ} {z : ℂ}
    (h : F =ᶠ[𝓝 z] fun _ => (0 : ℂ)) : localDbar F z = 0 := by
  rw [complexFibreRR_localDbar_congr h]
  simp only [localDbar, fderiv_const_apply, map_zero]

/-- The cutoff product `∂̄χ · h` is a smooth compactly supported function when `h` is
holomorphic on the punctured disc and `χ = 1` near the centre. -/
theorem complexFibreRR_cutoffProduct_contDiff {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1) {h : ℂ → ℂ}
    (hh : ∀ w ∈ Metric.ball z₀ R, w ≠ z₀ → AnalyticAt ℂ h w) :
    ContDiff ℝ ∞ (fun w => localDbar χ w * h w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hdb : ContDiff ℝ ∞ (fun x => localDbar χ x) :=
    (chartDbar (complexFibreRRBall z₀ R) χ).contDiff
  by_cases hw : w = z₀
  · subst hw
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [complexFibreRR_localDbar_eventually_zero χ hχ1] with x hx
    rw [hx, zero_mul]
  · by_cases hwB : w ∈ Metric.ball z₀ R
    · exact hdb.contDiffAt.mul ((hh w hwB hw).restrictScalars (𝕜 := ℝ)).contDiffAt
    · have hns : w ∉ tsupport (fun x => localDbar χ x) := fun hs =>
        hwB ((chartDbar (complexFibreRRBall z₀ R) χ).tsupport_subset hs)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hns] with x hx
      simp only [Pi.zero_apply] at hx
      rw [hx, zero_mul]

theorem complexFibreRR_cutoffProduct_tsupport {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (h : ℂ → ℂ) :
    tsupport (fun w => localDbar χ w * h w) ⊆ Metric.ball z₀ R :=
  (tsupport_mul_subset_left (f := fun x => localDbar χ x)).trans
    (chartDbar (complexFibreRRBall z₀ R) χ).tsupport_subset

theorem complexFibreRR_cutoffProduct_hasCompactSupport {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (h : ℂ → ℂ) :
    HasCompactSupport (fun w => localDbar χ w * h w) :=
  (chartDbar (complexFibreRRBall z₀ R) χ).hasCompactSupport.mul_right

/-! ### Point charts -/

/-- Chart discs at the points of a finite set, with disjoint physical images. -/
structure ComplexFibreRRPointCharts (S : Finset (ComplexRationalPoint C σ)) where
  /-- The chart at a point. -/
  chart : ComplexRationalPoint C σ → I
  mem : ∀ q, q ∈ (φ (chart q)).source
  /-- The radius at a point. -/
  rad : ComplexRationalPoint C σ → ℝ
  rad_pos : ∀ q, 0 < rad q
  ball_sub : ∀ q, Metric.closedBall ((φ (chart q)) q) (rad q) ⊆ (φ (chart q)).target
  disj : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' →
    ∀ w ∈ Metric.closedBall ((φ (chart q)) q) (rad q),
    ∀ w' ∈ Metric.closedBall ((φ (chart q')) q') (rad q'),
      (φ (chart q)).symm w ≠ (φ (chart q')).symm w'

theorem complexFibreRRPointCharts_nonempty (S : Finset (ComplexRationalPoint C σ)) :
    Nonempty (ComplexFibreRRPointCharts C σ hSmooth S) := by
  classical
  letI := complexRationalPoint_t2Space C σ
  obtain ⟨U, hU, hdisj⟩ := (S : Set (ComplexRationalPoint C σ)).toFinite.t2_separation
  have hex : ∀ q : ComplexRationalPoint C σ, ∃ i : I, ∃ r : ℝ, q ∈ (φ i).source ∧ 0 < r ∧
      Metric.closedBall ((φ i) q) r ⊆ (φ i).target ∩ (φ i).symm ⁻¹' U q := by
    intro q
    obtain ⟨i, -, hi⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover q
    have hV : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' U q) :=
      (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target (hU q).2
    have hmem : (φ i) q ∈ (φ i).target ∩ (φ i).symm ⁻¹' U q :=
      ⟨(φ i).map_source hi, by
        change (φ i).symm ((φ i) q) ∈ U q
        rw [(φ i).left_inv hi]
        exact (hU q).1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hmem
    exact ⟨i, ε / 2, hi, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose i r hi hr hsub using hex
  refine ⟨⟨i, hi, r, hr, fun q => (hsub q).trans inter_subset_left, ?_⟩⟩
  intro q hq q' hq' hne w hw w' hw' heq
  have h1 : (φ (i q)).symm w ∈ U q := (hsub q hw).2
  have h2 : (φ (i q')).symm w' ∈ U q' := (hsub q' hw').2
  rw [heq] at h1
  exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr hq) (Finset.mem_coe.mpr hq') hne) h1 h2

variable {C σ hSmooth}

namespace ComplexFibreRRPointCharts

variable {S : Finset (ComplexRationalPoint C σ)} (dat : ComplexFibreRRPointCharts C σ hSmooth S)

/-- The chart centre `z_q`. -/
abbrev centre (q : ComplexRationalPoint C σ) : ℂ := (φ (dat.chart q)) q

theorem centre_mem_target (q : ComplexRationalPoint C σ) :
    dat.centre q ∈ (φ (dat.chart q)).target := (φ (dat.chart q)).map_source (dat.mem q)

theorem ball_sub_target (q : ComplexRationalPoint C σ) :
    Metric.ball (dat.centre q) (dat.rad q) ⊆ (φ (dat.chart q)).target :=
  Metric.ball_subset_closedBall.trans (dat.ball_sub q)

/-- The cutoff `χ_q`, equal to `1` near `B̄(z_q, R_q/2)`. -/
def cutoff (q : ComplexRationalPoint C σ) : 𝓓(complexFibreRRBall (dat.centre q) (dat.rad q), ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff (complexFibreRRBall (dat.centre q) (dat.rad q))
      (Metric.closedBall (dat.centre q) (dat.rad q / 2)) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (half_lt_self (dat.rad_pos q))))

theorem cutoff_eq_one_nhdsSet (q : ComplexRationalPoint C σ) :
    ∀ᶠ w in 𝓝ˢ (Metric.closedBall (dat.centre q) (dat.rad q / 2)), dat.cutoff q w = 1 := by
  filter_upwards [chartCompactTargetCutoff_eq_one_nhds
    (complexFibreRRBall (dat.centre q) (dat.rad q)) _ (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball (half_lt_self (dat.rad_pos q)))] with w hw
  change ((_ : ℝ) : ℂ) = 1
  rw [hw]
  simp

theorem cutoff_eq_one_nhds (q : ComplexRationalPoint C σ) {w : ℂ}
    (hw : w ∈ Metric.closedBall (dat.centre q) (dat.rad q / 2)) :
    ∀ᶠ x in 𝓝 w, dat.cutoff q x = 1 :=
  (dat.cutoff_eq_one_nhdsSet q).filter_mono (nhds_le_nhdsSet hw)

theorem cutoff_eq_one_centre (q : ComplexRationalPoint C σ) :
    ∀ᶠ x in 𝓝 (dat.centre q), dat.cutoff q x = 1 :=
  dat.cutoff_eq_one_nhds q (Metric.mem_closedBall_self (by linarith [dat.rad_pos q]))

theorem cutoff_tsupport (q : ComplexRationalPoint C σ) :
    tsupport (dat.cutoff q) ⊆ Metric.ball (dat.centre q) (dat.rad q) :=
  (dat.cutoff q).tsupport_subset

/-- Within the disc of `q` the only point of `S` is `q`. -/
theorem symm_ne_of_mem_ball {q q' : ComplexRationalPoint C σ} (hq : q ∈ S) (hq' : q' ∈ S)
    {w : ℂ} (hw : w ∈ Metric.closedBall (dat.centre q) (dat.rad q)) (hne : q' ≠ q) :
    (φ (dat.chart q)).symm w ≠ q' := by
  intro h
  apply dat.disj q hq q' hq' (Ne.symm hne) w hw (dat.centre q')
    (Metric.mem_closedBall_self (dat.rad_pos q').le)
  rw [h, centre, (φ (dat.chart q')).left_inv (dat.mem q')]

end ComplexFibreRRPointCharts

/-! ### Transport of chart functions -/

variable (C σ hSmooth) in
open Classical in
/-- The chart function `h` in the chart `i`, transported to every chart, zero outside. -/
def complexFibreRRTr (i : I) (h : ℂ → ℂ) (j : I) (z : ℂ) : ℂ :=
  if (φ j).symm z ∈ (φ i).source then h ((φ i) ((φ j).symm z)) else 0

theorem complexFibreRRTr_of_mem {i : I} {h : ℂ → ℂ} {j : I} {z : ℂ}
    (hz : (φ j).symm z ∈ (φ i).source) :
    complexFibreRRTr C σ hSmooth i h j z = h (((φ j).symm.trans (φ i)) z) := by
  rw [complexFibreRRTr, if_pos hz]
  rfl

theorem complexFibreRRTr_of_not_mem {i : I} {h : ℂ → ℂ} {j : I} {z : ℂ}
    (hz : (φ j).symm z ∉ (φ i).source) : complexFibreRRTr C σ hSmooth i h j z = 0 := by
  rw [complexFibreRRTr, if_neg hz]

theorem complexFibreRRTr_transition (i : I) (h : ℂ → ℂ) {j k : I} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreRRTr C σ hSmooth i h j z =
      complexFibreRRTr C σ hSmooth i h k (((φ j).symm.trans (φ k)) z) := by
  have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z := (φ k).left_inv hz.2
  by_cases hs : (φ j).symm z ∈ (φ i).source
  · rw [complexFibreRRTr_of_mem hs, complexFibreRRTr_of_mem (by rw [hkinv]; exact hs)]
    change h ((φ i) ((φ j).symm z)) = h ((φ i) ((φ k).symm (((φ j).symm.trans (φ k)) z)))
    rw [hkinv]
  · rw [complexFibreRRTr_of_not_mem hs, complexFibreRRTr_of_not_mem (by rw [hkinv]; exact hs)]

theorem complexFibreRRTr_self {i : I} {h : ℂ → ℂ} {z : ℂ} (hz : z ∈ (φ i).target) :
    complexFibreRRTr C σ hSmooth i h i z = h z := by
  rw [complexFibreRRTr, if_pos ((φ i).map_target hz), (φ i).right_inv hz]

theorem complexFibreRRTr_eventually_comp {i : I} {h : ℂ → ℂ} {j : I} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ i)).source) :
    complexFibreRRTr C σ hSmooth i h j =ᶠ[𝓝 z] fun w => h (((φ j).symm.trans (φ i)) w) := by
  filter_upwards [((φ j).symm.trans (φ i)).open_source.mem_nhds hz] with w hw
  exact complexFibreRRTr_of_mem hw.2

theorem complexFibreRRTr_eventually_zero {i : I} {h : ℂ → ℂ} (hc : HasCompactSupport h)
    (hsub : tsupport h ⊆ (φ i).target) {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hK : (φ j).symm z ∉ (φ i).symm '' tsupport h) :
    ∀ᶠ w in 𝓝 z, complexFibreRRTr C σ hSmooth i h j w = 0 := by
  letI := complexRationalPoint_t2Space C σ
  have hcl : IsClosed ((φ i).symm '' tsupport h) :=
    (hc.image_of_continuousOn ((φ i).continuousOn_symm.mono hsub)).isClosed
  have hpull := ((φ j).continuousAt_symm hz).eventually (hcl.isOpen_compl.mem_nhds hK)
  filter_upwards [hpull] with w hw
  by_cases hs : (φ j).symm w ∈ (φ i).source
  · rw [complexFibreRRTr_of_mem hs]
    apply image_eq_zero_of_notMem_tsupport
    intro h'
    exact hw ⟨_, h', (φ i).left_inv hs⟩
  · exact complexFibreRRTr_of_not_mem hs

/-- Smoothness of a transported smooth compactly supported chart function. -/
theorem complexFibreRRTr_contDiffAt {i : I} {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hsub : tsupport h ⊆ (φ i).target) {j : I} {z : ℂ}
    (hz : z ∈ (φ j).target) : ContDiffAt ℝ ∞ (complexFibreRRTr C σ hSmooth i h j) z := by
  by_cases hs : (φ j).symm z ∈ (φ i).source
  · have hzT : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz, hs⟩
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i)
        z hzT).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hh.contDiffAt.comp z hT).congr_of_eventuallyEq
      (complexFibreRRTr_eventually_comp hzT)
  · have hK : (φ j).symm z ∉ (φ i).symm '' tsupport h := by
      rintro ⟨y, hy, hyz⟩
      exact hs (hyz ▸ (φ i).map_target (hsub hy))
    exact contDiffAt_const.congr_of_eventuallyEq
      (complexFibreRRTr_eventually_zero hc hsub hz hK)

open Classical in
/-- `∂̄` of a transported chart function (the Wirtinger chain rule). -/
theorem complexFibreRRTr_localDbar {i : I} {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hsub : tsupport h ⊆ (φ i).target) {j : I} {z : ℂ}
    (hz : z ∈ (φ j).target) :
    localDbar (complexFibreRRTr C σ hSmooth i h j) z =
      if (φ j).symm z ∈ (φ i).source then
        localDbar h (((φ j).symm.trans (φ i)) z) * star (deriv ((φ j).symm.trans (φ i)) z)
      else 0 := by
  classical
  by_cases hs : (φ j).symm z ∈ (φ i).source
  · have hzT : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz, hs⟩
    rw [if_pos hs, complexFibreRR_localDbar_congr (complexFibreRRTr_eventually_comp hzT)]
    exact localDbar_comp_of_hasDerivAt ((hh.differentiable (by simp)) _)
      (complexFibreFrameTransition_hasDerivAt C σ hSmooth O j i hzT)
  · have hK : (φ j).symm z ∉ (φ i).symm '' tsupport h := by
      rintro ⟨y, hy, hyz⟩
      exact hs (hyz ▸ (φ i).map_target (hsub hy))
    rw [if_neg hs]
    exact complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
      (complexFibreRRTr_eventually_zero hc hsub hz hK)

end ArithCoh.Archimedean
