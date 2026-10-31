module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusForms
public import RequestProject.Jorgenson.Degeneration.FayBaseTateData
public import RequestProject.Jorgenson.Degeneration.FayFixedBaseNormalization

/-!
# The fixed normalized first-kind basis of the marked flat torus

For the marked flat torus `torusBase b hb` / `torusBaseAtlas b hb` and Codex's A-chain
`aChain b hb` (the old A-cycle of `torusSeeds b hb`):

* `baseDW b hb`: the base differential `dW` (coefficient `chartScale i` in chart `i`), whose
  restriction to the exterior is `oneDiff` (`restrict_baseDW`), so its `aChain`-period is `1`;
* `extQuot ω f`: for an exterior differential `ω` and its regular disk germs `f`, the function
  `ω / dW` on the whole torus (on the deleted disks it is `f k / ε`);
* `extQuot_const` (Liouville): for a regular exterior differential this function is constant;
* **`torusFirstKindBasis b hb : FixedNormalizedFirstKindBasis (torusBase b hb)
  (torusBaseAtlas b hb) markedFirst markedSecond (fun _ => 1) (fun _ => aChain b hb)`**: every
  regular exterior differential is its `aChain`-period times `dW`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

/-- The base differential `dW` on the marked torus atlas. -/
def baseDW : Differential (torusBaseAtlas b hb) ℂ :=
  ⟨fun i _ => chartScale b i, fun _ => differentiableOn_const _, fun i j z hz => by
    change chartScale b i = deriv (transition (baseChart b hb) i j) z • chartScale b j
    rw [transition_deriv b hb i j hz, smul_eq_mul]
    have := chartScale_ne_zero b hb j
    field_simp⟩

@[simp] theorem coefficient_baseDW (i : Idx) (z : ℂ) :
    coefficient (baseDW b hb) i z = chartScale b i := rfl

theorem restrict_baseDW :
    restrict (baseDW b hb) (ext b hb) (torusBase b hb).exterior_nonempty = oneDiff b hb := by
  apply Subtype.ext
  funext i z
  change chartScale b i = chartScale b i * 1
  rw [mul_one]

theorem aChain_baseDW :
    (aChain b hb).integral (restrict (baseDW b hb) (ext b hb) (torusBase b hb).exterior_nonempty) =
      1 := by
  rw [restrict_baseDW]
  exact aChain_oneDiff b hb

/-! ### Exterior coefficients -/

variable {b hb}

theorem extChart_apply (i : Idx) (x : ext b hb) :
    (extAtlas b hb).chart i x = baseChart b hb i x := rfl

theorem extChart_mem_source {i : Idx} {x : ext b hb} (hx : (x : FlatTorus) ∈ (baseChart b hb i).source) :
    x ∈ ((extAtlas b hb).chart i).source := by
  change x ∈ ((baseChart b hb i).subtypeRestr (torusBase b hb).exterior_nonempty).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact hx

/-- The covector law of an exterior differential, in flat form. -/
theorem ext_coeff_rel (ω : Differential (extAtlas b hb) ℂ) (x : ext b hb) {i j : Idx}
    (hi : (x : FlatTorus) ∈ (baseChart b hb i).source)
    (hj : (x : FlatTorus) ∈ (baseChart b hb j).source) :
    coefficient ω i (baseChart b hb i x) / chartScale b i =
      coefficient ω j (baseChart b hb j x) / chartScale b j := by
  have hxi := extChart_mem_source hi
  have hxj := extChart_mem_source hj
  set z := (extAtlas b hb).chart i x
  have hz : z ∈ (transition (extAtlas b hb).chart i j).source := by
    refine ⟨((extAtlas b hb).chart i).map_source hxi, ?_⟩
    change ((extAtlas b hb).chart i).symm z ∈ ((extAtlas b hb).chart j).source
    rw [((extAtlas b hb).chart i).left_inv hxi]
    exact hxj
  have hTz : transition (extAtlas b hb).chart i j z = baseChart b hb j x := by
    change (extAtlas b hb).chart j (((extAtlas b hb).chart i).symm z) = _
    rw [((extAtlas b hb).chart i).left_inv hxi]
    rfl
  obtain ⟨hT, -, hev⟩ := openAtlas_transition b hb (torusBase b hb).exterior_nonempty hz
  have h := coefficient_transform ω i j hz
  rw [hev.deriv_eq, transition_deriv b hb i j hT, hTz, smul_eq_mul] at h
  change coefficient ω i (baseChart b hb i x) = _ at h
  rw [h]
  have := chartScale_ne_zero b hb i
  have := chartScale_ne_zero b hb j
  field_simp

/-! ### The function `ω / dW` on the torus -/

variable (ω : Differential (extAtlas b hb) ℂ) (f : Fin 2 → ℂ → ℂ)

open scoped Classical in
/-- `ω / dW` on the exterior; on the deleted disks `f k / ε`. -/
def extQuot (p : FlatTorus) : ℂ :=
  if p ∈ ext b hb then
    coefficient ω (torusPtChart b hb p) (baseChart b hb (torusPtChart b hb p) p) /
      chartScale b (torusPtChart b hb p)
  else if p ∈ (baseChart b hb markedFirst).source then
    f 0 (baseChart b hb markedFirst p) / chartScale b markedFirst
  else f 1 (baseChart b hb markedSecond p) / chartScale b markedSecond

theorem extQuot_ext {p : FlatTorus} (hp : p ∈ ext b hb) {i : Idx}
    (hi : p ∈ (baseChart b hb i).source) :
    extQuot ω f p = coefficient ω i (baseChart b hb i p) / chartScale b i := by
  rw [extQuot, if_pos hp]
  exact ext_coeff_rel ω ⟨p, hp⟩ (torusPtChart_mem b hb p) hi

/-- The regularity hypotheses of `RegularFixedExterior`, unpacked. -/
structure RegHyp : Prop where
  first : ∀ x : ext b hb, (x : FlatTorus) ∈ (torusBase b hb).first.source →
    ‖(torusBase b hb).first x‖ < 1 →
      coefficient ω markedFirst ((torusBase b hb).first x) = f 0 ((torusBase b hb).first x)
  second : ∀ x : ext b hb, (x : FlatTorus) ∈ (torusBase b hb).second.source →
    ‖(torusBase b hb).second x‖ < 1 →
      coefficient ω markedSecond ((torusBase b hb).second x) = f 1 ((torusBase b hb).second x)

variable {ω f}

theorem extQuot_first (hreg : RegHyp ω f) {p : FlatTorus}
    (hp : p ∈ (baseChart b hb markedFirst).source) (hn : ‖baseChart b hb markedFirst p‖ < 1) :
    extQuot ω f p = f 0 (baseChart b hb markedFirst p) / chartScale b markedFirst := by
  by_cases he : p ∈ ext b hb
  · rw [extQuot_ext ω f he hp]
    exact congrArg (· / chartScale b markedFirst) (hreg.first ⟨p, he⟩ hp hn)
  · rw [extQuot, if_neg he, if_pos hp]

theorem extQuot_second (hreg : RegHyp ω f) {p : FlatTorus}
    (hp : p ∈ (baseChart b hb markedSecond).source) (hn : ‖baseChart b hb markedSecond p‖ < 1) :
    extQuot ω f p = f 1 (baseChart b hb markedSecond p) / chartScale b markedSecond := by
  by_cases he : p ∈ ext b hb
  · rw [extQuot_ext ω f he hp]
    exact congrArg (· / chartScale b markedSecond) (hreg.second ⟨p, he⟩ hp hn)
  · have hp1 : p ∉ (baseChart b hb markedFirst).source := fun h =>
      Set.disjoint_left.mp (torusBase b hb).disjoint h hp
    rw [extQuot, if_neg he, if_neg hp1]

theorem mem_deletedDisk_norm {e : OpenPartialHomeomorph FlatTorus ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {p : FlatTorus} (hp : p ∈ deletedDisk e) :
    p ∈ e.source ∧ ‖e p‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : z ∈ e.target := quarter_disk_subset he hz
  refine ⟨e.map_target hz', ?_⟩
  rw [e.right_inv hz']
  have : ‖z‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  linarith

/-- **Local holomorphic representation** of `ω / dW` in some chart around every point. -/
theorem extQuot_local (hreg : RegHyp ω f) (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1))
    (p : FlatTorus) :
    ∃ (i : Idx) (φ : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ p ∈ (baseChart b hb i).source ∧
      baseChart b hb i p ∈ V ∧ DifferentiableOn ℂ φ V ∧
      ∀ q ∈ (baseChart b hb i).source, baseChart b hb i q ∈ V → extQuot ω f q = φ (baseChart b hb i q) := by
  by_cases hp : p ∈ ext b hb
  · set i := torusPtChart b hb p
    have hpi := torusPtChart_mem b hb p
    refine ⟨i, fun z => coefficient ω i z / chartScale b i,
      (baseChart b hb i).target ∩ (baseChart b hb i).symm ⁻¹' (ext b hb : Set FlatTorus),
      (baseChart b hb i).isOpen_inter_preimage_symm (ext b hb).isOpen, hpi,
      ⟨(baseChart b hb i).map_source hpi, by
        simp only [mem_preimage, (baseChart b hb i).left_inv hpi]; exact hp⟩, ?_, ?_⟩
    · intro z hz
      have hsrc : (baseChart b hb i).symm z ∈ (baseChart b hb i).source :=
        (baseChart b hb i).map_target hz.1
      let x : ext b hb := ⟨(baseChart b hb i).symm z, hz.2⟩
      have hzx : z = (extAtlas b hb).chart i x := by
        rw [extChart_apply]; exact ((baseChart b hb i).right_inv hz.1).symm
      have hxt : z ∈ ((extAtlas b hb).chart i).target := by
        rw [hzx]; exact ((extAtlas b hb).chart i).map_source (extChart_mem_source hsrc)
      have hV : (baseChart b hb i).target ∩ (baseChart b hb i).symm ⁻¹' (ext b hb : Set FlatTorus) ∈
          𝓝 z := ((baseChart b hb i).isOpen_inter_preimage_symm (ext b hb).isOpen).mem_nhds hz
      have hext : ((extAtlas b hb).chart i).target ∈ 𝓝 z :=
        ((extAtlas b hb).chart i).open_target.mem_nhds hxt
      exact (((coefficient_holomorphic ω i).differentiableAt hext).div_const _).differentiableWithinAt
    · intro q hq hqV
      have hqe : q ∈ ext b hb := by
        have := hqV.2
        simp only [mem_preimage, (baseChart b hb i).left_inv hq] at this
        exact this
      exact extQuot_ext ω f hqe hq
  · have hp' : p ∈ deletedDisk (torusBase b hb).first ∪ deletedDisk (torusBase b hb).second := by
      by_contra h
      exact hp h
    rcases hp' with h1 | h2
    · obtain ⟨hs, hn⟩ := mem_deletedDisk_norm (torusBase b hb).first_disk h1
      refine ⟨markedFirst, fun z => f 0 z / chartScale b markedFirst, Metric.ball 0 1,
        Metric.isOpen_ball, hs, by simpa using hn, (hf 0).div_const _, ?_⟩
      intro q hq hqV
      exact extQuot_first hreg hq (by simpa using hqV)
    · obtain ⟨hs, hn⟩ := mem_deletedDisk_norm (torusBase b hb).second_disk h2
      refine ⟨markedSecond, fun z => f 1 z / chartScale b markedSecond, Metric.ball 0 1,
        Metric.isOpen_ball, hs, by simpa using hn, (hf 1).div_const _, ?_⟩
      intro q hq hqV
      exact extQuot_second hreg hq (by simpa using hqV)

theorem chart_nhds {i : Idx} {V : Set ℂ} (hV : IsOpen V) {p : FlatTorus}
    (hp : p ∈ (baseChart b hb i).source) (hpV : baseChart b hb i p ∈ V) :
    (baseChart b hb i).source ∩ baseChart b hb i ⁻¹' V ∈ 𝓝 p :=
  ((baseChart b hb i).isOpen_inter_preimage hV).mem_nhds ⟨hp, hpV⟩

theorem extQuot_continuous (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) : Continuous (extQuot ω f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, φ, V, hV, hp, hpV, hφ, hrep⟩ := extQuot_local hreg hf p
  have hev : extQuot ω f =ᶠ[𝓝 p] fun q => φ (baseChart b hb i q) := by
    filter_upwards [chart_nhds hV hp hpV] with q hq
    exact hrep q hq.1 hq.2
  refine ContinuousAt.congr ?_ hev.symm
  exact ((hφ.differentiableAt (hV.mem_nhds hpV)).continuousAt).comp
    ((baseChart b hb i).continuousAt hp)

/-- Near `W`, `chart i ∘ proj` is affine. -/
theorem chart_proj_eventually {i : Idx} {W : ℂ}
    (hp : proj b hb W ∈ (baseChart b hb i).source) :
    ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (baseChart b hb i).source ∧
      baseChart b hb i (proj b hb W') = (W' + (flat b i (baseChart b hb i (proj b hb W)) - W) -
        chartShift b i) / chartScale b i := by
  set c := fun W' => flat b i (baseChart b hb i (proj b hb W')) - W'
  have hU : ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (baseChart b hb i).source :=
    (continuous_proj b hb).continuousAt.preimage_mem_nhds
      ((baseChart b hb i).open_source.mem_nhds hp)
  have h1 : ContinuousAt (fun W' => baseChart b hb i (proj b hb W')) W :=
    ContinuousAt.comp (g := baseChart b hb i) ((baseChart b hb i).continuousAt hp)
      (continuous_proj b hb).continuousAt
  have hcont : ContinuousAt c W :=
    (ContinuousAt.comp (g := flat b i) (continuous_flat b i).continuousAt h1).sub
      continuousAt_id
  have hl : ∀ᶠ W' in 𝓝 W, c W' ∈ (lat b hb).lattice := by
    filter_upwards [hU] with W' hW'
    have := proj_flat_chart b hb i hW'
    exact (proj_eq_proj_iff b hb).mp this.symm
  have hconst := eventually_const_of_lat b hb hcont hl
  have hs := chartScale_ne_zero b hb i
  filter_upwards [hU, hconst] with W' hW' hc
  refine ⟨hW', ?_⟩
  change _ = (W' + c W - chartShift b i) / chartScale b i
  rw [← hc]
  simp only [c, flat]
  field_simp
  ring

theorem extQuot_proj_differentiable (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    Differentiable ℂ (fun W => extQuot ω f (proj b hb W)) := by
  intro W
  obtain ⟨i, φ, V, hV, hp, hpV, hφ, hrep⟩ := extQuot_local hreg hf (proj b hb W)
  have hφW := hφ.differentiableAt (hV.mem_nhds hpV)
  set c := flat b i (baseChart b hb i (proj b hb W)) - W
  have hcV : ∀ᶠ W' in 𝓝 W, baseChart b hb i (proj b hb W') ∈ V :=
    (ContinuousAt.comp (g := baseChart b hb i) ((baseChart b hb i).continuousAt hp)
      (continuous_proj b hb).continuousAt).preimage_mem_nhds (hV.mem_nhds hpV)
  have hev : (fun W' => extQuot ω f (proj b hb W')) =ᶠ[𝓝 W]
      fun W' => φ ((W' + c - chartShift b i) / chartScale b i) := by
    filter_upwards [chart_proj_eventually hp, hcV] with W' ⟨hW', heq⟩ hW'V
    rw [hrep _ hW' hW'V, heq]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hz0 : (W + c - chartShift b i) / chartScale b i = baseChart b hb i (proj b hb W) := by
    have hs := chartScale_ne_zero b hb i
    simp only [c, flat]
    field_simp
    ring
  have hd : DifferentiableAt ℂ φ ((W + c - chartShift b i) / chartScale b i) := by
    rw [hz0]; exact hφW
  exact hd.comp W (((differentiableAt_id.add_const _).sub_const _).div_const _)

/-- **Liouville on the torus**: `ω / dW` is constant. -/
theorem extQuot_const (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) (p : FlatTorus) :
    extQuot ω f p = extQuot ω f (proj b hb 0) := by
  have hbd : Bornology.IsBounded (range fun W => extQuot ω f (proj b hb W)) := by
    refine (isCompact_range (extQuot_continuous hreg hf)).isBounded.subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨_, rfl⟩
  have hp : proj b hb (flat b (torusPtChart b hb p) (baseChart b hb (torusPtChart b hb p) p)) = p :=
    proj_flat_chart b hb _ (torusPtChart_mem b hb p)
  rw [← hp]
  exact (extQuot_proj_differentiable hreg hf).apply_eq_apply_of_bounded hbd _ _

/-- **Every regular exterior differential is a constant multiple of `dW`**, on every exterior
chart target. -/
theorem regular_coeff_eq (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) (i : Idx) {z : ℂ}
    (hz : z ∈ ((extAtlas b hb).chart i).target) :
    coefficient ω i z = extQuot ω f (proj b hb 0) * chartScale b i := by
  set x := ((extAtlas b hb).chart i).symm z
  have hx := ((extAtlas b hb).chart i).map_target hz
  have hxz : (extAtlas b hb).chart i x = z := ((extAtlas b hb).chart i).right_inv hz
  have hxs : (x : FlatTorus) ∈ (baseChart b hb i).source := by
    have := hx
    change x ∈ ((baseChart b hb i).subtypeRestr (torusBase b hb).exterior_nonempty).source at this
    rw [OpenPartialHomeomorph.subtypeRestr_source] at this
    exact this
  have h := extQuot_ext ω f x.2 hxs
  rw [extQuot_const hreg hf] at h
  rw [extChart_apply] at hxz
  rw [hxz] at h
  rw [h]
  have := chartScale_ne_zero b hb i
  field_simp

theorem regular_eq_smul (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    classOf _ ω = classOf _ (extQuot ω f (proj b hb 0) • oneDiff b hb) := by
  rw [classOf_eq_iff]
  intro i z hz
  rw [regular_coeff_eq hreg hf i hz]
  change _ = extQuot ω f (proj b hb 0) * (chartScale b i * 1)
  ring

theorem regular_aPeriod (hreg : RegHyp ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    (aChain b hb).integral ω = extQuot ω f (proj b hb 0) := by
  rw [← ChartChain.classIntegral_classOf, regular_eq_smul hreg hf, ChartChain.classIntegral_classOf,
    ArithCoh.Theta.chartChain_integral_smul, aChain_oneDiff, mul_one]

variable (b hb)

/-- **The fixed normalized first-kind basis of the marked flat torus**, for Codex's A-chain. -/
def torusFirstKindBasis :
    FixedNormalizedFirstKindBasis (ι := Unit) (torusBase b hb) (torusBaseAtlas b hb) markedFirst
      markedSecond (fun _ => 1) (fun _ => aChain b hb) where
  form _ := baseDW b hb
  normalized a j := by
    rw [if_pos (Subsingleton.elim a j)]
    exact aChain_baseDW b hb
  complete ω hreg i z hz := by
    obtain ⟨f, hf, h1, h2⟩ := hreg
    have hR : RegHyp ω f := ⟨h1, h2⟩
    rw [Fintype.sum_unique, regular_aPeriod hR hf, regular_coeff_eq hR hf i hz]
    rfl

/-- The same basis, typed for the seeds `torusSeeds b hb`. -/
def torusSeedsFirstKindBasis :
    FixedNormalizedFirstKindBasis (torusBase b hb) (torusBaseAtlas b hb) markedFirst
      markedSecond (torusSeeds b hb).oldSegments (torusSeeds b hb).oldA :=
  torusFirstKindBasis b hb

end ArithCoh.Jorgenson.Degeneration.PairZero
