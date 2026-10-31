module

public import RequestProject.Jorgenson.ForwardJorgensonCitedInputs
public import RequestProject.Jorgenson.Surface.SpinPolyakovPaperJ
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flat-neck and capped-base metrics (gluing route, milestone G0 item 3)

See `docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, §2.1 and §6 item 3.

## Generic part: chart-supported weights

* `chartExtend 𝔛 j f`: a chart function `f : ℂ → ℝ` with compact support inside the target of
  the frame chart `j`, extended by zero to the surface. It is smooth in every frame chart
  (`chartExtend_frameSmooth`), and `chartSupportedWeight` packages it as a
  `ComplexFibreSmoothWeight`; read back in the chart `j` it is `f` itself
  (`chartSupportedWeight_chart`), and its support lies in the source of `j`
  (`chartSupportedWeight_tsupport_subset`).
* `exists_chart_bump`, `exists_surface_bump`: smooth bumps, equal to `1` on a given compact
  (resp. closed) set and supported in a given open set (resp. chart source).
* `addWeight`: the sum of two weights.

## The fibre: the flat neck

On the neck chart `Sum.inr ()` (target `τ.neck = {|τ| < |z| < 1}`) the grafted density is
`neckDensity τ A₁ A₂ = (1 - c₁ - c₂)·model + c₁ A₁ + c₂ (A₂ ∘ swap)·|swap'|²` with the end cutoffs
`c₁ = endCutoff (log|z|)`, `c₂ = endCutoff (log|τ/z|)`. The **flat-neck density**
`flatNeckDensity` replaces the hyperbolic model by the flat cylinder `|z|⁻²` (`|dz|²/|z|²`):
it is exactly flat on the central annulus `{|z| ≤ ¼, |τ/z| ≤ ¼}` (`flatNeckDensity_central`) and
equals the grafted density near both ends (where `c₁ + c₂ = 1`). The conformal weight
`flatNeckLogRatio = log (flat / grafted)` is supported in the closed annulus
`{2|τ| ≤ |z| ≤ ½}`, compact inside the neck (`flatNeckLogRatio_tsupport_subset`).

* `flatNeckWeight`: this weight on the plumbing spin charts (`plumbingDifferentialAtlas`);
  `flatFibreSpinLogDet`: log det of the spin Laplacian of the fibre with the flat-neck metric
  `e^Φ · grafted` (same spin line and partition as `plumbingSpinLogDet`).
* `flatNeckWeightScalar`, `flatFibreStructureConst`: the same on the scalar charts
  (`finitePlumbingAtlas`), for C3.

## The base: the capped metric

In each marked chart (`S.chart e = B.first`, resp. `B.second`), the **capped density**
`cappedDensity a δ = c·a + (1 - c)·capProfile δ` keeps the background `a` for `|z| ≥ ½`
(`c = 1`), and inside `|z| ≤ ¼` it is the rotationally symmetric profile
`capProfile δ z = (|z|² + δ² β(|z|²/δ²))⁻¹`, `β = 1` on `[0,1]`, `β = 0` on `[2,∞)`. It is
exactly the flat cylinder `|z|⁻²` on `2δ² ≤ |z|² ≤ 1/16` (`cappedDensity_cylinder`, a cylinder of
length `log(1/(4√2 δ))`) and the cap `(|z|² + δ²)⁻¹` (curvature `2δ²/(|z|²+δ²) > 0`) on
`|z| ≤ δ` (`cappedDensity_cap`). With `δ = capRadius L = e^{-L/2}/4` the cylinder has length
`L/2 - log √2`. (Positivity of the curvature on the transition annulus `δ ≤ |z| ≤ √2 δ`, i.e.
convexity of the whole cap, is **not** asserted here; it is a B6 obligation.)

* `cappedBaseWeight`: the sum of the two marked-chart weights `log (capped / a)`, each supported
  in `|z| ≤ ½` of its marked chart; `cappedBaseSpinLogDet`, `cappedBaseStructureConst`.

## Matched pairs

Under `CitedInputs.MatchedMarkedDisks` and a common `τ`, the two pair members have identical
neck data: the same neck target `τ.neck`, the same grafted density there
(`plumbingSpinAtlasMetric_neck_eq_of_matched`, `finitePlumbingMetric_neck_eq_of_matched`), the
same spin frame metric (`plumbingSpinFrameMetric_neck_eq_of_matched`), the same trivial spin
self-transition on the neck chart, and literally the same flattening weight in the neck chart
(`flatNeckWeight_chart_eq_of_matched`). On the bases the capped weights agree in the marked
charts (`cappedBaseWeight_chart_first_eq_of_matched`, `…_second_…`) and so do the background
densities on the unit disks.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

/-! ### Generic: smooth functions supported in an open set -/

theorem contDiff_of_contDiffOn_of_tsupport_subset {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hz)
  · have hz' : z ∉ tsupport f := fun h => hz (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at hz'
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hz'

theorem tsupport_add_subset {X : Type*} [TopologicalSpace X] (f g : X → ℝ) :
    tsupport (fun x => f x + g x) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal ?_ ((isClosed_tsupport f).union (isClosed_tsupport g))
  intro x hx
  by_contra h
  simp only [mem_union, not_or] at h
  have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport h.1
  have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport h.2
  exact hx (by simp [h1, h2])

/-- A smooth bump in the plane: `1` on a compact `K`, values in `[0, 1]`, compactly supported
inside an open `U ⊇ K`. -/
theorem exists_chart_bump {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : ℂ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ z, 0 ≤ b z ∧ b z ≤ 1) ∧ EqOn b 1 K := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left.mono_right hKV)
  have hsupp : tsupport g ⊆ closure V := by
    refine closure_mono fun z hz => ?_
    by_contra h
    exact hz (hg0 h)
  refine ⟨g, ?_, hVc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hVU,
    fun z => hg01 z, hg1⟩
  exact contMDiff_iff_contDiff.mp g.contMDiff

/-! ### Generic: chart-supported weights on a line atlas -/

section ChartSupported

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]

/-- A chart function extended by zero off the source of the frame chart `j`. -/
def chartExtend (𝔛 : LineAtlas 𝔐) (j : 𝔛.ι) (f : ℂ → ℝ) (p : 𝔐) : ℝ := by
  classical
  exact if p ∈ (complexFibreLineFrameChart 𝔛 j).source then
    f (complexFibreLineFrameChart 𝔛 j p) else 0

variable (𝔛 : LineAtlas 𝔐) (j : 𝔛.ι) {f : ℂ → ℝ}

theorem chartExtend_of_mem {p : 𝔐} (hp : p ∈ (complexFibreLineFrameChart 𝔛 j).source) :
    chartExtend 𝔛 j f p = f (complexFibreLineFrameChart 𝔛 j p) := by
  classical
  exact if_pos hp

theorem chartExtend_of_not_mem {p : 𝔐} (hp : p ∉ (complexFibreLineFrameChart 𝔛 j).source) :
    chartExtend 𝔛 j f p = 0 := by
  classical
  exact if_neg hp

theorem chartExtend_eq_zero_of_not_mem_image {p : 𝔐}
    (hp : p ∉ (complexFibreLineFrameChart 𝔛 j).symm '' tsupport f) : chartExtend 𝔛 j f p = 0 := by
  by_cases hs : p ∈ (complexFibreLineFrameChart 𝔛 j).source
  · rw [chartExtend_of_mem 𝔛 j hs]
    by_contra h
    exact hp ⟨_, subset_tsupport _ h, (complexFibreLineFrameChart 𝔛 j).left_inv hs⟩
  · exact chartExtend_of_not_mem 𝔛 j hs

theorem chartExtend_image_isCompact (hK : HasCompactSupport f)
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    IsCompact ((complexFibreLineFrameChart 𝔛 j).symm '' tsupport f) :=
  hK.image_of_continuousOn ((complexFibreLineFrameChart 𝔛 j).continuousOn_symm.mono hsub)

theorem chartExtend_image_subset_source
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    (complexFibreLineFrameChart 𝔛 j).symm '' tsupport f ⊆
      (complexFibreLineFrameChart 𝔛 j).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (complexFibreLineFrameChart 𝔛 j).map_target (hsub hz)

theorem chartExtend_tsupport_subset (hK : HasCompactSupport f)
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    tsupport (chartExtend 𝔛 j f) ⊆ (complexFibreLineFrameChart 𝔛 j).symm '' tsupport f := by
  refine closure_minimal (fun p hp => ?_) (chartExtend_image_isCompact 𝔛 j hK hsub).isClosed
  by_contra h
  exact hp (chartExtend_eq_zero_of_not_mem_image 𝔛 j h)

/-- **Smoothness of a chart-supported function in every frame chart.** -/
theorem chartExtend_frameSmooth (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ComplexFibreFrameSmoothWeight 𝔛 (chartExtend 𝔛 j f) := by
  intro i z hz
  apply ContDiffAt.contDiffWithinAt
  set φi := complexFibreLineFrameChart 𝔛 i
  set φj := complexFibreLineFrameChart 𝔛 j
  by_cases hp : φi.symm z ∈ φj.source
  · have hzT : z ∈ (φi.symm.trans φj).source := ⟨hz, hp⟩
    have hT : ContDiffAt ℝ ∞ (φi.symm.trans φj) z :=
      ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j z hzT).contDiffAt).restrict_scalars ℝ
    have hfT : ContDiffAt ℝ ∞ (fun w => f ((φi.symm.trans φj) w)) z :=
      hf.contDiffAt.comp z hT
    apply hfT.congr_of_eventuallyEq
    filter_upwards [(φi.symm.trans φj).open_source.mem_nhds hzT] with w hw
    exact chartExtend_of_mem 𝔛 j (f := f) (p := φi.symm w) hw.2
  · have hC := (chartExtend_image_isCompact 𝔛 j hK hsub).isClosed
    have hpC : φi.symm z ∉ φj.symm '' tsupport f := fun h =>
      hp (chartExtend_image_subset_source 𝔛 j hsub h)
    have hev : ∀ᶠ w in 𝓝 z, φi.symm w ∈ (φj.symm '' tsupport f)ᶜ :=
      (φi.continuousAt_symm hz).preimage_mem_nhds (hC.isOpen_compl.mem_nhds hpC)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hev] with w hw
    exact chartExtend_eq_zero_of_not_mem_image 𝔛 j hw

theorem chartExtend_exists_bound (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ p, |chartExtend 𝔛 j f p| ≤ C := by
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hK
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hs : p ∈ (complexFibreLineFrameChart 𝔛 j).source
  · rw [chartExtend_of_mem 𝔛 j hs]
    exact (hC _).trans (le_max_left _ _)
  · rw [chartExtend_of_not_mem 𝔛 j hs, abs_zero]
    exact le_max_right _ _

/-- **The chart-supported weight**: `f` (smooth, compactly supported inside the target of the
frame chart `j`) read on the whole surface. -/
def chartSupportedWeight (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ComplexFibreSmoothWeight 𝔛 where
  fn := chartExtend 𝔛 j f
  smooth := chartExtend_frameSmooth 𝔛 j hf hK hsub
  bound := Classical.choose (chartExtend_exists_bound 𝔛 j hf hK)
  bound_nonneg := (Classical.choose_spec (chartExtend_exists_bound 𝔛 j hf hK)).1
  abs_le := (Classical.choose_spec (chartExtend_exists_bound 𝔛 j hf hK)).2

variable (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
  (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target)

theorem chartSupportedWeight_fn :
    (chartSupportedWeight 𝔛 j f hf hK hsub).fn = chartExtend 𝔛 j f := rfl

/-- Read in its own chart, the chart-supported weight is `f` (everywhere on `ℂ`). -/
theorem chartSupportedWeight_chart :
    (chartSupportedWeight 𝔛 j f hf hK hsub).chart j = f := by
  funext z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target
  · rw [ComplexFibreSmoothWeight.chart_of_mem _ _ hz, chartSupportedWeight_fn,
      chartExtend_of_mem 𝔛 j ((complexFibreLineFrameChart 𝔛 j).map_target hz),
      (complexFibreLineFrameChart 𝔛 j).right_inv hz]
  · have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hsub h)
    classical
    simp [ComplexFibreSmoothWeight.chart, hz, h0]

/-- **Support lemma.** The chart-supported weight vanishes off a compact subset of the source of
the chart `j`. -/
theorem chartSupportedWeight_tsupport_subset :
    tsupport (chartSupportedWeight 𝔛 j f hf hK hsub).fn ⊆
      (complexFibreLineFrameChart 𝔛 j).source :=
  (chartExtend_tsupport_subset 𝔛 j hK hsub).trans (chartExtend_image_subset_source 𝔛 j hsub)

/-- A smooth bump on the surface: `1` on a closed set `C` inside the source of the chart `j`,
values in `[0,1]`, closed support inside that source. -/
theorem exists_surface_bump {C : Set 𝔐} (hC : IsClosed C)
    (hCs : C ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    ∃ ψ : 𝔐 → ℝ, ComplexFibreFrameSmoothWeight 𝔛 ψ ∧ (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) ∧
      tsupport ψ ⊆ (complexFibreLineFrameChart 𝔛 j).source ∧ EqOn ψ 1 C := by
  set φ := complexFibreLineFrameChart 𝔛 j
  have hKc : IsCompact (φ '' C) := hC.isCompact.image_of_continuousOn (φ.continuousOn.mono hCs)
  have hKt : φ '' C ⊆ φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact φ.map_source (hCs hp)
  obtain ⟨b, hb, hbK, hbU, hb01, hb1⟩ := exists_chart_bump hKc φ.open_target hKt
  refine ⟨chartExtend 𝔛 j b, chartExtend_frameSmooth 𝔛 j hb hbK hbU, fun p => ?_,
    (chartExtend_tsupport_subset 𝔛 j hbK hbU).trans (chartExtend_image_subset_source 𝔛 j hbU),
    fun p hp => ?_⟩
  · by_cases hs : p ∈ φ.source
    · rw [chartExtend_of_mem 𝔛 j hs]
      exact hb01 _
    · rw [chartExtend_of_not_mem 𝔛 j hs]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [chartExtend_of_mem 𝔛 j (hCs hp)]
    exact hb1 ⟨p, hp, rfl⟩

end ChartSupported

section AddWeight

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- The sum of two smooth weights. -/
def addWeight (W₁ W₂ : ComplexFibreSmoothWeight 𝔛) : ComplexFibreSmoothWeight 𝔛 where
  fn p := W₁.fn p + W₂.fn p
  smooth i := (W₁.smooth i).add (W₂.smooth i)
  bound := W₁.bound + W₂.bound
  bound_nonneg := add_nonneg W₁.bound_nonneg W₂.bound_nonneg
  abs_le p := (abs_add_le _ _).trans (add_le_add (W₁.abs_le p) (W₂.abs_le p))

theorem addWeight_chart (W₁ W₂ : ComplexFibreSmoothWeight 𝔛) (i : 𝔛.ι) (z : ℂ) :
    (addWeight W₁ W₂).chart i z = W₁.chart i z + W₂.chart i z := by
  classical
  unfold ComplexFibreSmoothWeight.chart
  split_ifs <;> simp [addWeight]

end AddWeight

/-! ### The flat-neck density on the plumbing annulus -/

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

section FlatNeck

variable (τ : Parameter) (A₁ A₂ : ℂ → ℝ)

/-- **The flat-neck density** on the neck: the grafted density `neckDensity` with the hyperbolic
model replaced by the flat cylinder `|z|⁻²`. -/
def flatNeckDensity (z : ℂ) : ℝ :=
  (1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖)) * (‖z‖ ^ 2)⁻¹ +
    endCutoff (Real.log ‖z‖) * A₁ z +
      endCutoff (Real.log ‖neckSwap τ z‖) * A₂ (neckSwap τ z) * swapJacobian τ z

theorem neck_ne_zero {τ : Parameter} {z : ℂ} (hz : z ∈ τ.neck) : z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)

theorem neck_mem_ball {τ : Parameter} {z : ℂ} (hz : z ∈ τ.neck) : z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using hz.2

theorem flatNeckDensity_pos {z : ℂ} (hz : z ∈ τ.neck) (hA₁ : 0 < A₁ z)
    (hA₂ : 0 < A₂ (neckSwap τ z)) : 0 < flatNeckDensity τ A₁ A₂ z := by
  have h0 := neck_ne_zero hz
  have hm : 0 < (‖z‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr h0) 2)
  have hj := swapJacobian_pos τ h0
  have hd := endCutoff_disjoint τ (Real.log ‖z‖)
  rw [← neckSwap_log τ h0] at hd
  rcases hd with h | h
  · simp only [flatNeckDensity, h, sub_zero, zero_mul, add_zero]
    have hp := convex_pair_pos (endCutoff_nonneg (Real.log ‖neckSwap τ z‖))
      (endCutoff_le_one _) hm (mul_pos hA₂ hj)
    nlinarith [hp]
  · simp only [flatNeckDensity, h, sub_zero, zero_mul, add_zero]
    exact convex_pair_pos (endCutoff_nonneg _) (endCutoff_le_one _) hm hA₁

theorem flatNeckDensity_smooth (hA₁ : ContDiffOn ℝ ∞ A₁ (Metric.ball 0 1))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (Metric.ball 0 1)) :
    ContDiffOn ℝ ∞ (flatNeckDensity τ A₁ A₂) τ.neck := by
  have hz0 : ∀ z ∈ τ.neck, z ≠ (0 : ℂ) := fun z hz => neck_ne_zero hz
  have hs' : ContDiffOn ℝ ∞ (fun z : ℂ => τ.value * z⁻¹) τ.neck :=
    contDiffOn_const.mul (contDiffOn_id.inv hz0)
  have hs : ContDiffOn ℝ ∞ (neckSwap τ) τ.neck := by
    simpa only [neckSwap, div_eq_mul_inv] using hs'
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) τ.neck := contDiffOn_id.norm ℂ hz0
  have hl := hn.log (fun z hz => norm_ne_zero_iff.mpr (hz0 z hz))
  have hn' := hs.norm ℂ (fun z hz => div_ne_zero τ.nonzero (hz0 z hz))
  have hl' := hn'.log (fun z hz => norm_ne_zero_iff.mpr (div_ne_zero τ.nonzero (hz0 z hz)))
  have hc₁ := endCutoff_smooth.comp_contDiffOn hl
  have hc₂ := endCutoff_smooth.comp_contDiffOn hl'
  have h1 : ContDiffOn ℝ ∞ A₁ τ.neck := hA₁.mono fun z hz => neck_mem_ball hz
  have h2 := hA₂.comp hs (fun z hz => neck_mem_ball (neckSwap_mem τ hz))
  have hd : ContDiffOn ℝ ∞ (fun z : ℂ => τ.value * (z ^ 2)⁻¹) τ.neck :=
    contDiffOn_const.mul ((contDiffOn_id.pow 2).inv (fun z hz => pow_ne_zero _ (hz0 z hz)))
  have hj : ContDiffOn ℝ ∞ (swapJacobian τ) τ.neck := by
    simpa only [swapJacobian, div_eq_mul_inv] using hd.norm_sq ℂ
  have hm : ContDiffOn ℝ ∞ (fun z : ℂ => (‖z‖ ^ 2)⁻¹) τ.neck :=
    (hn.pow 2).inv fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz0 z hz))
  exact ((((contDiffOn_const.sub hc₁).sub hc₂).mul hm).add (hc₁.mul h1)).add
    ((hc₂.mul h2).mul hj)

/-- **Exactly flat** (`|dz|²/|z|²`) on the central annulus `|z| ≤ ¼`, `|τ/z| ≤ ¼`. -/
theorem flatNeckDensity_central {z : ℂ} (hz : z ∈ τ.neck) (h1 : ‖z‖ ≤ (1 / 4 : ℝ))
    (h2 : ‖neckSwap τ z‖ ≤ (1 / 4 : ℝ)) : flatNeckDensity τ A₁ A₂ z = (‖z‖ ^ 2)⁻¹ := by
  have hp := (norm_nonneg τ.value).trans_lt hz.1
  have hp' := (norm_nonneg τ.value).trans_lt (neckSwap_mem τ hz).1
  simp [flatNeckDensity, endCutoff_log_zero hp h1, endCutoff_log_zero hp' h2]

/-- Where the central weight `1 - c₁ - c₂` vanishes the two densities agree. -/
theorem flatNeckDensity_eq_of_central_zero {z : ℂ}
    (h : 1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖) = 0) :
    flatNeckDensity τ A₁ A₂ z = neckDensity τ A₁ A₂ z := by
  simp only [flatNeckDensity, neckDensity, h, zero_mul, zero_add]

theorem central_zero_of_outer {z : ℂ} (hz : z ∈ τ.neck) (hr : (1 / 2 : ℝ) ≤ ‖z‖) :
    1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
  have h0 := neck_ne_zero hz
  have h1 := endCutoff_log_one hr
  have h2 : endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
    have hd := endCutoff_disjoint τ (Real.log ‖z‖)
    rw [← neckSwap_log τ h0] at hd
    rcases hd with h | h
    · rw [h1] at h; norm_num at h
    · exact h
  rw [h1, h2]; norm_num

theorem central_zero_of_inner {z : ℂ} (hz : z ∈ τ.neck) (hr : (1 / 2 : ℝ) ≤ ‖neckSwap τ z‖) :
    1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
  have h0 := neck_ne_zero hz
  have h2 := endCutoff_log_one hr
  have h1 : endCutoff (Real.log ‖z‖) = 0 := by
    have hd := endCutoff_disjoint τ (Real.log ‖z‖)
    rw [← neckSwap_log τ h0] at hd
    rcases hd with h | h
    · exact h
    · rw [h2] at h; norm_num at h
  rw [h1, h2]; norm_num

theorem log_div_self (x : ℝ) : Real.log (x / x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [div_self hx, Real.log_one]

/-- **The flattening weight** `Φ = log(flat / grafted)` on the neck chart, extended by `0`. -/
def flatNeckLogRatio (z : ℂ) : ℝ := by
  classical
  exact if z ∈ τ.neck then Real.log (flatNeckDensity τ A₁ A₂ z / neckDensity τ A₁ A₂ z) else 0

/-- The closed annulus `{2|τ| ≤ |z| ≤ ½}` carrying the flattening weight. -/
def flatNeckAnnulus : Set ℂ := {z | 2 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2}

theorem flatNeckAnnulus_isCompact : IsCompact (flatNeckAnnulus τ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 2)).subset fun z hz => ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2

theorem flatNeckAnnulus_subset_neck : flatNeckAnnulus τ ⊆ τ.neck := by
  intro z hz
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem flatNeckLogRatio_eq_zero_of_not_mem {z : ℂ} (hz : z ∉ flatNeckAnnulus τ) :
    flatNeckLogRatio τ A₁ A₂ z = 0 := by
  classical
  unfold flatNeckLogRatio
  split_ifs with hn
  · have h0 := neck_ne_zero hn
    have hc : 1 - endCutoff (Real.log ‖z‖) - endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
      simp only [flatNeckAnnulus, mem_setOf_eq, not_and_or, not_le] at hz
      rcases hz with h | h
      · apply central_zero_of_inner τ hn
        have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
        have hzp : 0 < ‖z‖ := norm_pos_iff.mpr h0
        rw [neckSwap, norm_div, le_div_iff₀ hzp]
        linarith
      · exact central_zero_of_outer τ hn h.le
    rw [flatNeckDensity_eq_of_central_zero τ A₁ A₂ hc, log_div_self]
  · rfl

/-- **Support lemma (fibre).** The flattening weight is supported in the closed annulus
`{2|τ| ≤ |z| ≤ ½}`, a compact subset of the neck. -/
theorem flatNeckLogRatio_tsupport_subset :
    tsupport (flatNeckLogRatio τ A₁ A₂) ⊆ flatNeckAnnulus τ :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (flatNeckLogRatio_eq_zero_of_not_mem τ A₁ A₂ h))
    (flatNeckAnnulus_isCompact τ).isClosed

theorem flatNeckLogRatio_hasCompactSupport : HasCompactSupport (flatNeckLogRatio τ A₁ A₂) :=
  (flatNeckAnnulus_isCompact τ).of_isClosed_subset (isClosed_tsupport _)
    (flatNeckLogRatio_tsupport_subset τ A₁ A₂)

theorem flatNeckLogRatio_tsupport_subset_neck :
    tsupport (flatNeckLogRatio τ A₁ A₂) ⊆ τ.neck :=
  (flatNeckLogRatio_tsupport_subset τ A₁ A₂).trans (flatNeckAnnulus_subset_neck τ)

theorem flatNeckLogRatio_contDiff (hA₁ : ContDiffOn ℝ ∞ A₁ (Metric.ball 0 1))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (Metric.ball 0 1)) (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < A₁ z)
    (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < A₂ z) :
    ContDiff ℝ ∞ (flatNeckLogRatio τ A₁ A₂) := by
  classical
  refine contDiff_of_contDiffOn_of_tsupport_subset τ.neck.isOpen ?_
    (flatNeckLogRatio_tsupport_subset_neck τ A₁ A₂)
  have hpos : ∀ z ∈ τ.neck, 0 < flatNeckDensity τ A₁ A₂ z ∧ 0 < neckDensity τ A₁ A₂ z :=
    fun z hz => ⟨flatNeckDensity_pos τ A₁ A₂ hz (hp₁ z (neck_mem_ball hz))
        (hp₂ _ (neck_mem_ball (neckSwap_mem τ hz))),
      neckDensity_pos τ A₁ A₂ hz (hp₁ z (neck_mem_ball hz))
        (hp₂ _ (neck_mem_ball (neckSwap_mem τ hz)))⟩
  have h := ((flatNeckDensity_smooth τ A₁ A₂ hA₁ hA₂).div (neckDensity_smooth τ A₁ A₂ hA₁ hA₂)
    (fun z hz => (hpos z hz).2.ne')).log (fun z hz => (div_pos (hpos z hz).1 (hpos z hz).2).ne')
  refine h.congr fun z hz => ?_
  have hz' : z ∈ τ.neck := hz
  simp [flatNeckLogRatio, hz']

/-- The grafted density on the neck only reads the background on the unit disks. -/
theorem neckDensity_congr {A₁' A₂' : ℂ → ℝ} (h₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁ z = A₁' z)
    (h₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₂ z = A₂' z) {z : ℂ} (hz : z ∈ τ.neck) :
    neckDensity τ A₁ A₂ z = neckDensity τ A₁' A₂' z := by
  simp only [neckDensity, h₁ z (neck_mem_ball hz), h₂ _ (neck_mem_ball (neckSwap_mem τ hz))]

theorem flatNeckDensity_congr {A₁' A₂' : ℂ → ℝ} (h₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁ z = A₁' z)
    (h₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₂ z = A₂' z) {z : ℂ} (hz : z ∈ τ.neck) :
    flatNeckDensity τ A₁ A₂ z = flatNeckDensity τ A₁' A₂' z := by
  simp only [flatNeckDensity, h₁ z (neck_mem_ball hz), h₂ _ (neck_mem_ball (neckSwap_mem τ hz))]

/-- The flattening weight only reads the background on the unit disks. -/
theorem flatNeckLogRatio_congr {A₁' A₂' : ℂ → ℝ} (h₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁ z = A₁' z)
    (h₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₂ z = A₂' z) :
    flatNeckLogRatio τ A₁ A₂ = flatNeckLogRatio τ A₁' A₂' := by
  classical
  funext z
  unfold flatNeckLogRatio
  split_ifs with hz
  · rw [flatNeckDensity_congr τ A₁ A₂ h₁ h₂ hz, neckDensity_congr τ A₁ A₂ h₁ h₂ hz]
  · rfl

end FlatNeck

/-! ### The capped density on a marked disk -/

section Cap

/-- Radial cutoff: `1` for `|z| ≥ ½`, `0` for `|z| ≤ ¼`. -/
def outerCut (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - 1 / 16) / (3 / 16))

theorem outerCut_one {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) : outerCut z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [norm_nonneg z]

theorem outerCut_zero {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 1 / 16) : outerCut z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

theorem outerCut_contDiff : ContDiff ℝ ∞ outerCut :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem outerCut_mem (z : ℂ) : 0 ≤ outerCut z ∧ outerCut z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cap-closing factor `β(|z|²/δ²)`: `1` for `|z| ≤ δ`, `0` for `|z|² ≥ 2δ²`. -/
def capClose (δ : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2 / δ ^ 2)

/-- The rotationally symmetric cap profile `(|z|² + δ² β(|z|²/δ²))⁻¹`. -/
def capProfile (δ : ℝ) (z : ℂ) : ℝ := (‖z‖ ^ 2 + δ ^ 2 * capClose δ z)⁻¹

theorem capProfile_denom_pos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    0 < ‖z‖ ^ 2 + δ ^ 2 * capClose δ z := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  by_cases h : ‖z‖ ^ 2 ≤ δ ^ 2
  · have h1 : capClose δ z = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : ‖z‖ ^ 2 / δ ^ 2 ≤ 1 := (div_le_one hδ2).mpr h
      linarith
    rw [h1]; nlinarith [sq_nonneg ‖z‖]
  · have := Real.smoothTransition.nonneg (2 - ‖z‖ ^ 2 / δ ^ 2)
    push_neg at h
    unfold capClose
    nlinarith

theorem capProfile_pos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 < capProfile δ z :=
  inv_pos.mpr (capProfile_denom_pos hδ z)

theorem capProfile_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (capProfile δ) := by
  have hc : ContDiff ℝ ∞ (capClose δ) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  exact ((contDiff_norm_sq ℝ).add (contDiff_const.mul hc)).inv fun z =>
    (capProfile_denom_pos hδ z).ne'

/-- **The capped density** in a marked chart: the background `a` for `|z| ≥ ½`, the cap profile
for `|z| ≤ ¼`. -/
def cappedDensity (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ :=
  outerCut z * a z + (1 - outerCut z) * capProfile δ z

theorem cappedDensity_pos (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (ha : 0 < a z) :
    0 < cappedDensity a δ z := by
  have h := convex_pair_pos (outerCut_mem z).1 (outerCut_mem z).2 (capProfile_pos hδ z) ha
  unfold cappedDensity
  linarith

theorem cappedDensity_outer (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    cappedDensity a δ z = a z := by
  simp [cappedDensity, outerCut_one hz]

/-- **The flat cylinder** `|dz|²/|z|²` on `2δ² ≤ |z|² ≤ 1/16`. -/
theorem cappedDensity_cylinder (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (h1 : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) (h2 : ‖z‖ ^ 2 ≤ 1 / 16) :
    cappedDensity a δ z = (‖z‖ ^ 2)⁻¹ := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hc : capClose δ z = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : 2 ≤ ‖z‖ ^ 2 / δ ^ 2 := (le_div_iff₀ hδ2).mpr (by linarith)
    linarith
  simp [cappedDensity, capProfile, outerCut_zero h2, hc]

/-- **The cap** `(|z|² + δ²)⁻¹ |dz|²` (curvature `2δ²/(|z|²+δ²) > 0`) on `|z| ≤ δ ≤ ¼`. -/
theorem cappedDensity_cap (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {z : ℂ}
    (hz : ‖z‖ ≤ δ) : cappedDensity a δ z = (‖z‖ ^ 2 + δ ^ 2)⁻¹ := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hz2 : ‖z‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hc : capClose δ z = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have : ‖z‖ ^ 2 / δ ^ 2 ≤ 1 := (div_le_one hδ2).mpr hz2
    linarith
  have ho : outerCut z = 0 := outerCut_zero (by nlinarith)
  simp [cappedDensity, capProfile, ho, hc]

/-- The cap radius for neck length `L`: `δ = e^{-L/2}/4`, so the flat cylinder of the capped
density has length `log(1/(4√2 δ)) = L/2 - log √2`. -/
def capRadius (L : ℝ) : ℝ := Real.exp (-L / 2) / 4

theorem capRadius_pos (L : ℝ) : 0 < capRadius L := div_pos (Real.exp_pos _) (by norm_num)

/-- **The capping weight** `log(capped / a)` on the unit disk of a marked chart. -/
def capChartFn (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then Real.log (cappedDensity a δ z / a z) else 0

theorem capChartFn_eq_zero_of_half_le (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    capChartFn a δ z = 0 := by
  classical
  unfold capChartFn
  split_ifs
  · rw [cappedDensity_outer a δ hz, log_div_self]
  · rfl

/-- **Support lemma (base).** The capping weight is supported in `|z| ≤ ½`. -/
theorem capChartFn_tsupport_subset (a : ℂ → ℝ) (δ : ℝ) :
    tsupport (capChartFn a δ) ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal (fun z hz => by
    by_contra h
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
    exact hz (capChartFn_eq_zero_of_half_le a δ h.le)) Metric.isClosed_closedBall

theorem capChartFn_hasCompactSupport (a : ℂ → ℝ) (δ : ℝ) : HasCompactSupport (capChartFn a δ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (capChartFn_tsupport_subset a δ)

theorem closedBall_half_subset_ball : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball 0 1 :=
  Metric.closedBall_subset_ball (by norm_num)

theorem capChartFn_contDiff (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    ContDiff ℝ ∞ (capChartFn a δ) := by
  classical
  refine contDiff_of_contDiffOn_of_tsupport_subset Metric.isOpen_ball ?_
    ((capChartFn_tsupport_subset a δ).trans closedBall_half_subset_ball)
  have hd : ContDiffOn ℝ ∞ (cappedDensity a δ) (Metric.ball 0 1) :=
    (outerCut_contDiff.contDiffOn.mul ha).add
      ((contDiffOn_const.sub outerCut_contDiff.contDiffOn).mul (capProfile_contDiff hδ).contDiffOn)
  have h := (hd.div ha fun z hz => (hp z hz).ne').log fun z hz =>
    (div_pos (cappedDensity_pos a hδ (hp z hz)) (hp z hz)).ne'
  refine h.congr fun z hz => ?_
  simp [capChartFn, hz]

theorem capChartFn_congr {a a' : ℂ → ℝ} (δ : ℝ) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, a z = a' z) :
    capChartFn a δ = capChartFn a' δ := by
  classical
  funext z
  unfold capChartFn
  split_ifs with hz
  · simp only [cappedDensity, h z hz]
  · rfl

/-- The capping weight of a marked chart `j` whose target contains the closed unit disk. -/
def markedCapWeight {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    (𝔛 : LineAtlas 𝔐) (j : 𝔛.ι) (a : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ComplexFibreSmoothWeight 𝔛 :=
  chartSupportedWeight 𝔛 j (capChartFn a δ) (capChartFn_contDiff a hδ ha hp)
    (capChartFn_hasCompactSupport a δ)
    ((capChartFn_tsupport_subset a δ).trans
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans hdisk))

end Cap

/-! ### Generic two-chart capped weight -/

section CappedGeneric

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]

theorem chartExtend_eq_zero_of_disjoint (𝔛 : LineAtlas 𝔐) {j k : 𝔛.ι} (f : ℂ → ℝ)
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 j).source (complexFibreLineFrameChart 𝔛 k).source)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 k).target) :
    chartExtend 𝔛 j f ((complexFibreLineFrameChart 𝔛 k).symm z) = 0 :=
  chartExtend_of_not_mem 𝔛 j fun h =>
    hd.ne_of_mem h ((complexFibreLineFrameChart 𝔛 k).map_target hz) rfl

/-- The chart reading of a chart-supported weight in a chart with disjoint source is `0`. -/
theorem chartSupportedWeight_chart_of_disjoint (𝔛 : LineAtlas 𝔐) {j k : 𝔛.ι} {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hsub : tsupport f ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 j).source
      (complexFibreLineFrameChart 𝔛 k).source) :
    (chartSupportedWeight 𝔛 j f hf hK hsub).chart k = 0 := by
  classical
  funext z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 k).target
  · rw [ComplexFibreSmoothWeight.chart_of_mem _ _ hz, chartSupportedWeight_fn]
    exact chartExtend_eq_zero_of_disjoint 𝔛 f hd hz
  · simp [ComplexFibreSmoothWeight.chart, hz]

variable (𝔛 : LineAtlas 𝔐) (e₁ e₂ : 𝔛.ι) (a₁ a₂ : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
  (ha₁ : ContDiffOn ℝ ∞ a₁ (Metric.ball 0 1)) (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₁ z)
  (ha₂ : ContDiffOn ℝ ∞ a₂ (Metric.ball 0 1)) (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₂ z)
  (hd₁ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₁).target)
  (hd₂ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₂).target)

/-- The sum of the capping weights of two marked charts. -/
def twoCapWeight : ComplexFibreSmoothWeight 𝔛 :=
  addWeight (markedCapWeight 𝔛 e₁ a₁ δ hδ ha₁ hp₁ hd₁) (markedCapWeight 𝔛 e₂ a₂ δ hδ ha₂ hp₂ hd₂)

theorem twoCapWeight_chart_first
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₁ = capChartFn a₁ δ := by
  funext z
  rw [twoCapWeight, addWeight_chart, markedCapWeight, markedCapWeight,
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis.symm]
  simp

theorem twoCapWeight_chart_second
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₂ = capChartFn a₂ δ := by
  funext z
  rw [twoCapWeight, addWeight_chart, markedCapWeight, markedCapWeight,
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis]
  simp

/-- **Support lemma (base).** The capped weight lives in the two marked chart sources. -/
theorem twoCapWeight_tsupport_subset :
    tsupport (twoCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).fn ⊆
      (complexFibreLineFrameChart 𝔛 e₁).source ∪ (complexFibreLineFrameChart 𝔛 e₂).source :=
  (tsupport_add_subset _ _).trans (union_subset_union
    (chartSupportedWeight_tsupport_subset 𝔛 e₁ _ _ _)
    (chartSupportedWeight_tsupport_subset 𝔛 e₂ _ _ _))

end CappedGeneric

/-! ### The plumbing fibres -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]

theorem baseMetric_marked_smooth (A : AtlasMetric (baseMetricChart (X := X)))
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ complexGroupoid.maximalAtlas X)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ c.target) :
    ContDiffOn ℝ ∞ (A.weight ⟨c, hc⟩) (Metric.ball 0 1) :=
  (A.smooth ⟨c, hc⟩).mono (Metric.ball_subset_closedBall.trans hdisk)

theorem baseMetric_marked_pos (A : AtlasMetric (baseMetricChart (X := X)))
    {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ complexGroupoid.maximalAtlas X)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ c.target) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < A.weight ⟨c, hc⟩ z :=
  fun z hz => A.positive ⟨c, hc⟩ z (hdisk (Metric.ball_subset_closedBall hz))

variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The neck chart of the plumbing spin atlas has target `τ.neck`. -/
theorem differentialChart_neck_target :
    (differentialChart B τ S (Sum.inr ())).target = τ.neck := by
  ext z
  simp only [differentialChart, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    neckDifferentialAtlas, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

/-- The neck chart of the scalar plumbing atlas has target `τ.neck`. -/
theorem metricChart_neck_target : (metricChart B τ (Sum.inr ())).target = τ.neck := by
  ext z
  simp only [metricChart, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

/-- The flattening weight read with the background of `A` on the two marked unit disks. -/
abbrev fibreFlatChartFn : ℂ → ℝ :=
  flatNeckLogRatio τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩)

theorem fibreFlatChartFn_contDiff : ContDiff ℝ ∞ (fibreFlatChartFn B τ hfirst hsecond A) :=
  flatNeckLogRatio_contDiff τ _ _ (baseMetric_marked_smooth A hfirst B.first_disk)
    (baseMetric_marked_smooth A hsecond B.second_disk) (baseMetric_marked_pos A hfirst B.first_disk)
    (baseMetric_marked_pos A hsecond B.second_disk)

/-- **The flat-neck weight on the plumbing spin charts** (neck chart `Sum.inr ()`). -/
def flatNeckWeight : ComplexFibreSmoothWeight
    (PaperJ.surfaceScalarAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)) :=
  chartSupportedWeight _ (Sum.inr ()) (fibreFlatChartFn B τ hfirst hsecond A)
    (fibreFlatChartFn_contDiff B τ hfirst hsecond A) (flatNeckLogRatio_hasCompactSupport τ _ _)
    ((flatNeckLogRatio_tsupport_subset_neck τ _ _).trans
      (differentialChart_neck_target B τ S).symm.subset)

theorem flatNeckWeight_chart :
    (flatNeckWeight B τ S hcharts hfirst hsecond A).chart (Sum.inr ()) =
      fibreFlatChartFn B τ hfirst hsecond A :=
  chartSupportedWeight_chart _ _ _ _ _

/-- **Support lemma.** The flat-neck weight lives in the neck chart source. -/
theorem flatNeckWeight_tsupport_subset :
    tsupport (flatNeckWeight B τ S hcharts hfirst hsecond A).fn ⊆
      (differentialChart B τ S (Sum.inr ())).source :=
  chartSupportedWeight_tsupport_subset _ _ _ _ _

/-- **The flat-neck weight on the scalar plumbing charts** (for C3). -/
def flatNeckWeightScalar :
    ComplexFibreSmoothWeight (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  chartSupportedWeight _ (Sum.inr ()) (fibreFlatChartFn B τ hfirst hsecond A)
    (fibreFlatChartFn_contDiff B τ hfirst hsecond A) (flatNeckLogRatio_hasCompactSupport τ _ _)
    ((flatNeckLogRatio_tsupport_subset_neck τ _ _).trans (metricChart_neck_target B τ).symm.subset)

theorem flatNeckWeightScalar_chart :
    (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart (Sum.inr ()) =
      fibreFlatChartFn B τ hfirst hsecond A :=
  chartSupportedWeight_chart _ _ _ _ _

theorem flatNeckWeightScalar_tsupport_subset :
    tsupport (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).fn ⊆
      (metricChart B τ (Sum.inr ())).source :=
  chartSupportedWeight_tsupport_subset _ _ _ _ _

/-- **c of the flat-neck fibre** (scalar structure constant, AtlasPort normalization). -/
def flatFibreStructureConst : ℝ :=
  Lemma62Surface.structureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
    (plumbingPartition B τ S hcharts hfirst hsecond A)
    ((flatNeckWeightScalar B τ S hcharts hfirst hsecond A).conformalArea
      (plumbingArea B τ S hcharts hfirst hsecond A) 1)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

variable (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first)
  (he₂ : S.chart e₂ = B.second)

/-- The flat-neck metric `e^Φ · grafted` on the plumbing spin charts. -/
abbrev flatFibreMetric :
    AtlasMetric (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁)
      (he₂ ▸ hcharts e₂)).chart :=
  PaperJ.conformalAtlasMetric (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁)
      (he₂ ▸ hcharts e₂))
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
    (flatNeckWeight B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)

/-- **log det Δ_S of the flat-neck fibre**: Codex's plumbing spin line and partition (as in
`plumbingSpinLogDet`), with the flat-neck area density and its spin metric. -/
def flatFibreSpinLogDet : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (spinAnalyticArea (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂))
    (spinAnalyticMetric (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂)))

/-- h⁰(S) = 0 on the grafted fibre (spectral form). -/
def FibreSpinNoHarmonic : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)))

/-- h⁰(S) = 0 on the flat-neck fibre (spectral form). -/
def FlatFibreSpinNoHarmonic : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (spinAnalyticArea (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂))
      (spinAnalyticMetric (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreMetric B τ S hcharts A e₁ e₂ he₁ he₂))))

end Fibre

/-! ### The bases -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

theorem marked_first_disk (he₁ : S.chart e₁ = B.first) : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart e₁).target := by
  rw [he₁]; exact B.first_disk

theorem marked_second_disk (he₂ : S.chart e₂ = B.second) : Metric.closedBall (0 : ℂ) 1 ⊆ (S.chart e₂).target := by
  rw [he₂]; exact B.second_disk

theorem marked_disjoint (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    Disjoint (S.chart e₁).source (S.chart e₂).source := by
  rw [he₁, he₂]; exact B.disjoint

/-- **The capped-base weight on the spin charts of the base**: neck length `L`, cap radius
`capRadius L`, supported in the two marked disks. -/
def cappedBaseWeight (L : ℝ) : ComplexFibreSmoothWeight (PaperJ.surfaceScalarAtlas S) :=
  twoCapWeight _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩) (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem cappedBaseWeight_chart_first (L : ℝ) :
    (cappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      capChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoCapWeight_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeight_chart_second (L : ℝ) :
    (cappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      capChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoCapWeight_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeight_tsupport_subset (L : ℝ) :
    tsupport (cappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoCapWeight_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The same capped weight on the scalar charts of the base (for C3). -/
def cappedBaseWeightScalar (L : ℝ) :
    ComplexFibreSmoothWeight (CitedInputs.baseLineAtlas S hcharts A) :=
  twoCapWeight _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩) (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem cappedBaseWeightScalar_chart_first (L : ℝ) :
    (cappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      capChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoCapWeight_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeightScalar_chart_second (L : ℝ) :
    (cappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      capChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoCapWeight_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeightScalar_tsupport_subset (L : ℝ) :
    tsupport (cappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoCapWeight_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **c of the capped base** (scalar structure constant). -/
def cappedBaseStructureConst (L : ℝ) : ℝ :=
  Lemma62Surface.structureConst (CitedInputs.baseLineAtlas S hcharts A)
    (CitedInputs.basePartition S hcharts A)
    ((cappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).conformalArea
      (CitedInputs.baseArea S hcharts A) 1)
    (CitedInputs.baseUnitMetric S hcharts A)

variable (P : SpinAtlas S)

/-- The capped metric `e^Φ A` on the base charts. -/
abbrev cappedBaseMetric (L : ℝ) : AtlasMetric S.chart :=
  PaperJ.conformalAtlasMetric S (CitedInputs.baseAtlasMetric S hcharts A)
    (cappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L)

/-- **log det Δ_S of the capped base** (neck length `L`): the spin line of `P` (as in
`baseSpinLogDet`) with the capped area density and its spin metric. -/
def cappedBaseSpinLogDet (L : ℝ) : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas P) (spinAnalyticPartition P)
    (spinAnalyticArea P (cappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))
    (spinAnalyticMetric P (cappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L)))

/-- h⁰(S) = 0 on the capped base (spectral form). -/
def CappedBaseSpinNoHarmonic (L : ℝ) : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas P)
      (spinAnalyticPartition P) (spinAnalyticArea P (cappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))
      (spinAnalyticMetric P (cappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))))

end Base

/-! ### Matched pairs: identical neck data -/

section Matched

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
  (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
  (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (τ : Parameter)

variable {B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀} in
theorem matched_ball
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨B₁.first, hfirst₁⟩ z = A₀.weight ⟨B₀.first, hfirst₀⟩ z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        A₁.weight ⟨B₁.second, hsecond₁⟩ z = A₀.weight ⟨B₀.second, hsecond₀⟩ z) :=
  ⟨fun z hz => (hm z (Metric.ball_subset_closedBall hz)).1,
    fun z hz => (hm z (Metric.ball_subset_closedBall hz)).2⟩

/-- **Matched pairs, flattening weight.** With a common `τ`, the two flat-neck weights are the
same function in the neck chart. -/
theorem fibreFlatChartFn_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    fibreFlatChartFn B₁ τ hfirst₁ hsecond₁ A₁ = fibreFlatChartFn B₀ τ hfirst₀ hsecond₀ A₀ :=
  flatNeckLogRatio_congr τ _ _ (matched_ball hm).1 (matched_ball hm).2

theorem flatNeckWeight_chart_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    (flatNeckWeight B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).chart (Sum.inr ()) =
      (flatNeckWeight B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).chart (Sum.inr ()) := by
  rw [flatNeckWeight_chart, flatNeckWeight_chart, fibreFlatChartFn_eq_of_matched _ _ _ _ _ _ _ _ τ hm]

theorem flatNeckWeightScalar_chart_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    (flatNeckWeightScalar B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).chart (Sum.inr ()) =
      (flatNeckWeightScalar B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).chart (Sum.inr ()) := by
  rw [flatNeckWeightScalar_chart, flatNeckWeightScalar_chart,
    fibreFlatChartFn_eq_of_matched _ _ _ _ _ _ _ _ τ hm]

/-- **Matched pairs, grafted density on the neck chart (spin charts).** -/
theorem plumbingSpinAtlasMetric_neck_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀)
    {z : ℂ} (hz : z ∈ τ.neck) :
    (plumbingSpinAtlasMetric B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).weight (Sum.inr ()) z =
      (plumbingSpinAtlasMetric B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).weight (Sum.inr ()) z := by
  rw [plumbingSpinAtlasMetric_neck_weight _ _ _ _ _ _ _ hz,
    plumbingSpinAtlasMetric_neck_weight _ _ _ _ _ _ _ hz]
  exact neckDensity_congr τ _ _ (matched_ball hm).1 (matched_ball hm).2 hz

/-- **Matched pairs, grafted density on the neck chart (scalar charts).** -/
theorem finitePlumbingMetric_neck_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀)
    {z : ℂ} (hz : z ∈ τ.neck) :
    (finitePlumbingMetric B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).weight (Sum.inr ()) z =
      (finitePlumbingMetric B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).weight (Sum.inr ()) z :=
  neckDensity_congr τ _ _ (matched_ball hm).1 (matched_ball hm).2 hz

variable (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)

/-- **Matched pairs, spin frames on the neck chart.** The plumbing spin frame metric `ρ^{1/2}`
agrees on the neck chart, and the spin self-transition of the neck chart is trivial on both
fibres (the NS twist of the neck frame `(dz)^{1/2}` is only seen by the transitions to the
exterior charts, which are not used by the local terms). -/
theorem plumbingSpinFrameMetric_neck_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) {z : ℂ} (hz : z ∈ τ.neck) :
    (plumbingSpinAnalyticMetric B₁ τ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁).weight (Sum.inr ()) z =
      (plumbingSpinAnalyticMetric B₀ τ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀).weight
        (Sum.inr ()) z ∧
    (plumbingSpinLineAtlas B₁ τ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁).coeff (Sum.inr ()) (Sum.inr ()) z =
      1 ∧
    (plumbingSpinLineAtlas B₀ τ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀).coeff (Sum.inr ()) (Sum.inr ()) z =
      1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperJ.plumbing_spin_metric, PaperJ.plumbing_spin_metric,
      plumbingSpinAnalyticArea_original_weight, plumbingSpinAnalyticArea_original_weight,
      plumbingSpinAtlasMetric_neck_eq_of_matched _ _ _ _ _ _ _ _ _ _ _ _ τ hm hz]
  · exact LineAtlas.coeff_self _ _ _ ((differentialChart_neck_target B₁ τ S₁).symm ▸ hz)
  · exact LineAtlas.coeff_self _ _ _ ((differentialChart_neck_target B₀ τ S₀).symm ▸ hz)

theorem baseIndex_eq {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c c' : OpenPartialHomeomorph X ℂ} (h : c = c') (hc : c ∈ complexGroupoid.maximalAtlas X)
    (hc' : c' ∈ complexGroupoid.maximalAtlas X) :
    (⟨c, hc⟩ : BaseMetricIndex X) = ⟨c', hc'⟩ := Subtype.ext h

/-- **Matched pairs, background on the marked charts of the bases.** -/
theorem baseMarked_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩ z = A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩ z) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩ z = A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩ z) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [baseIndex_eq he₁₁ (hcharts₁ e₁₁) (he₁₁ ▸ hcharts₁ e₁₁),
      baseIndex_eq he₁₀ (hcharts₀ e₁₀) (he₁₀ ▸ hcharts₀ e₁₀)]
    exact (hm z hz).1
  · rw [baseIndex_eq he₂₁ (hcharts₁ e₂₁) (he₂₁ ▸ hcharts₁ e₂₁),
      baseIndex_eq he₂₀ (hcharts₀ e₂₀) (he₂₀ ▸ hcharts₀ e₂₀)]
    exact (hm z hz).2

/-- **Matched pairs, capped weights in the marked charts.** -/
theorem cappedBaseWeight_chart_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (L : ℝ) :
    (cappedBaseWeight B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₁₁ =
        (cappedBaseWeight B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₁₀ ∧
      (cappedBaseWeight B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₂₁ =
        (cappedBaseWeight B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₂₀ := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  rw [cappedBaseWeight_chart_first, cappedBaseWeight_chart_first, cappedBaseWeight_chart_second,
    cappedBaseWeight_chart_second]
  exact ⟨capChartFn_congr _ fun z hz => h.1 z (Metric.ball_subset_closedBall hz),
    capChartFn_congr _ fun z hz => h.2 z (Metric.ball_subset_closedBall hz)⟩

end Matched

end ArithCoh.Jorgenson.Gluing
