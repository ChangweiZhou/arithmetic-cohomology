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

/-! ### The cutoff section `(1 - Σ χ_q) f u` -/

section CutoffSection

variable {S : Finset (ComplexRationalPoint C σ)} (dat : ComplexFibreRRPointCharts C σ hSmooth S)

/-- `Σ_q χ_q`, transported to the chart `j`. -/
def complexFibreRRCutoffSum (j : I) (z : ℂ) : ℂ :=
  ∑ a : S, complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) j z

theorem complexFibreRRCutoff_contDiff (q : ComplexRationalPoint C σ) :
    ContDiff ℝ ∞ (⇑(dat.cutoff q)) := (dat.cutoff q).contDiff

theorem complexFibreRRCutoff_tsupport_target (q : ComplexRationalPoint C σ) :
    tsupport (⇑(dat.cutoff q)) ⊆ (φ (dat.chart q)).target :=
  (dat.cutoff_tsupport q).trans (dat.ball_sub_target q)

theorem complexFibreRRCutoffSum_transition {j k : I} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreRRCutoffSum dat j z = complexFibreRRCutoffSum dat k (((φ j).symm.trans (φ k)) z) :=
  Finset.sum_congr rfl fun a _ => complexFibreRRTr_transition _ _ hz

theorem complexFibreRRCutoffSum_contDiffAt {j : I} {z : ℂ} (hz : z ∈ (φ j).target) :
    ContDiffAt ℝ ∞ (complexFibreRRCutoffSum dat j) z := by
  unfold complexFibreRRCutoffSum
  exact ContDiffAt.sum fun a _ => complexFibreRRTr_contDiffAt
    (complexFibreRRCutoff_contDiff dat a.val) (dat.cutoff a.val).hasCompactSupport
    (complexFibreRRCutoff_tsupport_target dat a.val) hz

/-- The physical image of the cutoff support of `q` avoids every other point of `S`. -/
theorem complexFibreRR_not_mem_cutoffImage {q p : ComplexRationalPoint C σ} (hq : q ∈ S)
    (hp : p ∈ S) (hne : p ≠ q) :
    p ∉ (φ (dat.chart q)).symm '' tsupport (⇑(dat.cutoff q)) := by
  rintro ⟨y, hy, hyp⟩
  exact dat.symm_ne_of_mem_ball hq hp
    (Metric.ball_subset_closedBall (dat.cutoff_tsupport q hy)) hne hyp

/-- Near a point of `S`, `Σ_q χ_q = 1`. -/
theorem complexFibreRRCutoffSum_eventually_one {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hp : (φ j).symm z ∈ S) :
    ∀ᶠ w in 𝓝 z, complexFibreRRCutoffSum dat j w = 1 := by
  classical
  set p := (φ j).symm z
  have hzT : z ∈ ((φ j).symm.trans (φ (dat.chart p))).source := ⟨hz, dat.mem p⟩
  have hTz : ((φ j).symm.trans (φ (dat.chart p))) z = dat.centre p := rfl
  have hcT : Tendsto ((φ j).symm.trans (φ (dat.chart p))) (𝓝 z) (𝓝 (dat.centre p)) := by
    have := ((φ j).symm.trans (φ (dat.chart p))).continuousAt hzT
    rwa [ContinuousAt, hTz] at this
  have hone : ∀ᶠ w in 𝓝 z, complexFibreRRTr C σ hSmooth (dat.chart p) (dat.cutoff p) j w = 1 := by
    filter_upwards [complexFibreRRTr_eventually_comp hzT,
      hcT.eventually (dat.cutoff_eq_one_centre p)] with w hw hw1
    rw [hw, hw1]
  have hzero : ∀ a : S, a.val ≠ p → ∀ᶠ w in 𝓝 z,
      complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) j w = 0 := fun a ha =>
    complexFibreRRTr_eventually_zero (dat.cutoff a.val).hasCompactSupport
      (complexFibreRRCutoff_tsupport_target dat a.val) hz
      (complexFibreRR_not_mem_cutoffImage dat a.property hp (Ne.symm ha))
  have hall : ∀ᶠ w in 𝓝 z, ∀ a ∈ (Finset.univ : Finset S),
      complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) j w =
        if a = ⟨p, hp⟩ then 1 else 0 := by
    rw [Finset.eventually_all]
    intro a _
    by_cases ha : a = ⟨p, hp⟩
    · subst ha
      filter_upwards [hone] with w hw
      rw [if_pos rfl]
      exact hw
    · have ha' : a.val ≠ p := fun h => ha (Subtype.ext h)
      filter_upwards [hzero a ha'] with w hw
      rw [if_neg ha]
      exact hw
  filter_upwards [hall] with w hw
  rw [complexFibreRRCutoffSum, Finset.sum_congr rfl hw, Finset.sum_ite_eq']
  simp

variable {D : ComplexFibreAnalyticDivisor C σ} (hS : ∀ q, D q ≠ 0 → q ∈ S)
  (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
include hS

theorem complexFibreRR_L_analyticAt {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hzS : (φ j).symm z ∉ S) : AnalyticAt ℂ (f.val j) z :=
  f.property.1 j z hz (by
    by_contra h
    exact hzS (hS _ h))

/-- The coefficient of the cutoff section. -/
def complexFibreRRCutoffCoeff (j : I) (z : ℂ) : ℂ :=
  (1 - complexFibreRRCutoffSum dat j z) * (f.val j z * u j z)

omit hS in
theorem complexFibreRRCutoffCoeff_eventually_zero {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hp : (φ j).symm z ∈ S) :
    complexFibreRRCutoffCoeff dat f j =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
  filter_upwards [complexFibreRRCutoffSum_eventually_one dat hz hp] with w hw
  rw [complexFibreRRCutoffCoeff, hw, sub_self, zero_mul]

theorem complexFibreRRCutoffCoeff_contDiffOn (j : I) :
    ContDiffOn ℝ ∞ (complexFibreRRCutoffCoeff dat f j) (φ j).target := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hp : (φ j).symm z ∈ S
  · exact contDiffAt_const.congr_of_eventuallyEq
      (complexFibreRRCutoffCoeff_eventually_zero dat f hz hp)
  · have hf := (complexFibreRR_L_analyticAt hS f hz hp).restrictScalars (𝕜 := ℝ)
    have hu := ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth j z
      hz).restrictScalars (𝕜 := ℝ))
    exact (contDiffAt_const.sub (complexFibreRRCutoffSum_contDiffAt dat hz)).mul
      (hf.contDiffAt.mul hu.contDiffAt)

/-- **The cutoff section** `(1 - Σ χ_q) f u`, an actual global smooth section. -/
def complexFibreRRCutoffSection : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤ := by
  refine ⟨fun j z => complexFibreRRCutoffCoeff dat f j z.val, fun j => ?_, ?_⟩
  · exact ⟨complexFibreRRCutoffCoeff dat f j,
      (complexFibreRRCutoffCoeff_contDiffOn dat hS f j).mono (fun _ hz => hz.1), fun _ => rfl⟩
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    change complexFibreRRCutoffCoeff dat f j z =
      complexFibreLineFrameCoefficient C σ hSmooth O j k z *
        complexFibreRRCutoffCoeff dat f k (((φ j).symm.trans (φ k)) z)
    rw [complexFibreRRCutoffCoeff, complexFibreRRCutoffCoeff,
      complexFibreRRCutoffSum_transition dat hjk, f.property.2.2.1 j k z hjk,
      complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth j k z hjk]
    ring

/-- The chart coefficient `-∂̄χ_q · f u` of the boundary form. -/
def complexFibreRRResidueCoeff (a : S) : ℂ → ℂ :=
  fun w => localDbar (dat.cutoff a.val) w *
    (-(f.val (dat.chart a.val) w * u (dat.chart a.val) w))

theorem complexFibreRR_ball_analytic (a : S) {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val)) (hwz : w ≠ dat.centre a.val) :
    AnalyticAt ℂ (fun x => -(f.val (dat.chart a.val) x * u (dat.chart a.val) x)) w := by
  have hwt := dat.ball_sub_target a.val hw
  have hnS : (φ (dat.chart a.val)).symm w ∉ S := by
    intro hS'
    by_cases heq : (φ (dat.chart a.val)).symm w = a.val
    · apply hwz
      rw [← (φ (dat.chart a.val)).right_inv hwt, heq]
    · exact dat.symm_ne_of_mem_ball a.property hS' (Metric.ball_subset_closedBall hw) heq rfl
  exact ((complexFibreRR_L_analyticAt hS f hwt hnS).mul
    (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth _ w hwt)).neg

/-- The boundary chart forms. -/
def complexFibreRRResidueForms : ComplexFibreRRChartForms C σ hSmooth S where
  chart a := dat.chart a.val
  coeff := complexFibreRRResidueCoeff dat f
  smooth a := complexFibreRR_cutoffProduct_contDiff (dat.cutoff a.val)
    (dat.cutoff_eq_one_centre a.val) (fun w hw hwz => complexFibreRR_ball_analytic dat hS f a hw hwz)
  compact a := complexFibreRR_cutoffProduct_hasCompactSupport (dat.cutoff a.val) _
  supp a := (complexFibreRR_cutoffProduct_tsupport (dat.cutoff a.val) _).trans
    (dat.ball_sub_target a.val)

/-- **`∂̄` of the cutoff section.** -/
theorem complexFibreRRCutoffCoeff_localDbar {j : I} {z : ℂ} (hz : z ∈ (φ j).target) :
    localDbar (complexFibreRRCutoffCoeff dat f j) z =
      ∑ a : S, complexFibreMLFormCoeff C σ hSmooth (dat.chart a.val)
        (complexFibreRRResidueCoeff dat f a) j z := by
  classical
  by_cases hp : (φ j).symm z ∈ S
  · rw [complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
      (complexFibreRRCutoffCoeff_eventually_zero dat f hz hp)]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hs : (φ j).symm z ∈ (φ (dat.chart a.val)).source
    · rw [complexFibreMLFormCoeff, if_pos hs]
      have hzero : localDbar (dat.cutoff a.val) ((φ (dat.chart a.val)) ((φ j).symm z)) = 0 := by
        by_cases ha : (φ j).symm z = a.val
        · rw [ha]
          exact (complexFibreRR_localDbar_eventually_zero (dat.cutoff a.val)
            (dat.cutoff_eq_one_centre a.val)).self_of_nhds
        · have hns : (φ (dat.chart a.val)) ((φ j).symm z) ∉ tsupport (⇑(dat.cutoff a.val)) := by
            intro hm
            exact complexFibreRR_not_mem_cutoffImage dat a.property hp ha
              ⟨_, hm, (φ (dat.chart a.val)).left_inv hs⟩
          change chartDbar _ (dat.cutoff a.val) _ = 0
          exact image_eq_zero_of_notMem_tsupport (fun hm =>
            hns (chartDbar_support _ (dat.cutoff a.val) hm))
      simp only [complexFibreRRResidueCoeff, hzero, zero_mul, mul_zero]
    · rw [complexFibreMLFormCoeff, if_neg hs]
  · have hf := complexFibreRR_L_analyticAt hS f hz hp
    have hu := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth j z hz
    have hB : HasDerivAt (fun w => f.val j w * u j w) (deriv (fun w => f.val j w * u j w) z) z :=
      (hf.mul hu).differentiableAt.hasDerivAt
    have hA : DifferentiableAt ℝ (fun w => 1 - complexFibreRRCutoffSum dat j w) z :=
      (contDiffAt_const.sub (complexFibreRRCutoffSum_contDiffAt dat hz)).differentiableAt
        (by simp)
    have hmul := localDbar_mul_of_hasDerivAt hA hB
    change localDbar (fun w => (1 - complexFibreRRCutoffSum dat j w) *
      (f.val j w * u j w)) z = _
    rw [hmul]
    have hdiff : ∀ a ∈ (Finset.univ : Finset S), DifferentiableAt ℝ
        (complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) j) z :=
      fun a _ => (complexFibreRRTr_contDiffAt (complexFibreRRCutoff_contDiff dat a.val)
        (dat.cutoff a.val).hasCompactSupport (complexFibreRRCutoff_tsupport_target dat a.val)
        hz).differentiableAt (by simp)
    have hA' : localDbar (fun w => 1 - complexFibreRRCutoffSum dat j w) z =
        -∑ a : S, localDbar
          (complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) j) z := by
      unfold localDbar complexFibreRRCutoffSum
      rw [fderiv_const_sub, fderiv_fun_sum hdiff, map_neg, map_sum]
    rw [hA', neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [complexFibreRRTr_localDbar (complexFibreRRCutoff_contDiff dat a.val)
      (dat.cutoff a.val).hasCompactSupport (complexFibreRRCutoff_tsupport_target dat a.val) hz,
      complexFibreMLFormCoeff]
    by_cases hs : (φ j).symm z ∈ (φ (dat.chart a.val)).source
    · have hzT : z ∈ ((φ j).symm.trans (φ (dat.chart a.val))).source := ⟨hz, hs⟩
      rw [if_pos hs, if_pos hs, f.property.2.2.1 j _ z hzT,
        complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth j _ z hzT]
      have hT : ((φ j).symm.trans (φ (dat.chart a.val))) z =
          (φ (dat.chart a.val)) ((φ j).symm z) := rfl
      simp only [complexFibreRRResidueCoeff, complexFibreFormFrameCoefficient]
      rw [hT]
      ring
    · rw [if_neg hs, if_neg hs, zero_mul, neg_zero]

theorem complexFibreRRCutoffSection_dbar :
    complexFibreOpenLineDbar C σ hSmooth O ⊤ (complexFibreRRCutoffSection dat hS f) =
      (complexFibreRRResidueForms dat hS f).form := by
  apply Subtype.ext
  funext j z
  have hz : z.val ∈ (φ j).target := z.property.1
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth O ⊤ _ j
    (complexFibreRRCutoffCoeff dat f j) z.val (fun _ => rfl) z.property]
  rw [ComplexFibreRRChartForms.form, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  change form01 (localDbar (complexFibreRRCutoffCoeff dat f j) z.val) = _
  rw [complexFibreRRCutoffCoeff_localDbar dat hS f hz]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.sum_apply]
  change (∑ a : S, complexFibreMLFormCoeff C σ hSmooth (dat.chart a.val)
      (complexFibreRRResidueCoeff dat f a) j z.val) * star v =
    ∑ a : S, complexFibreMLFormCoeff C σ hSmooth (dat.chart a.val)
      (complexFibreRRResidueCoeff dat f a) j z.val * star v
  rw [Finset.sum_mul]

/-- **The residue theorem on `X_σ`.** For `f ∈ L(D)` with `supp D ⊆ S` and every holomorphic
one-form `θ`, `Σ_{q ∈ S} ∫ ∂̄χ_q · f · θ = 0` in the charts `i_q`. -/
theorem complexFibreRR_residue_theorem (θ : Forms) :
    ∑ a : S, ∫ w, localDbar (dat.cutoff a.val) w *
      (f.val (dat.chart a.val) w * θ.val (dat.chart a.val) w) = 0 := by
  set t := (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm θ
  have ht : ∀ i w, θ.val i w = u i w * t.val i w := by
    intro i w
    have := congrArg (fun η : Forms => η.val i w)
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).apply_symm_apply θ)
    exact this.symm
  have h := complexFibreRR_residue_sum_eq_zero (complexFibreRRResidueForms dat hS f)
    (complexFibreRRCutoffSection dat hS f) (complexFibreRRCutoffSection_dbar dat hS f) t
  rw [ComplexFibreRRChartForms.pairing] at h
  have hpt : ∀ a : S, (∫ w, t.val (dat.chart a.val) w *
      complexFibreRRResidueCoeff dat f a w) =
      -∫ w, localDbar (dat.cutoff a.val) w *
        (f.val (dat.chart a.val) w * θ.val (dat.chart a.val) w) := by
    intro a
    rw [← integral_neg]
    congr 1
    funext w
    rw [ht]
    simp only [complexFibreRRResidueCoeff]
    ring
  simp only [complexFibreRRResidueForms, hpt, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

end CutoffSection

end ArithCoh.Archimedean
