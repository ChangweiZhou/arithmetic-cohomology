module

public import RequestProject.Jorgenson.Degeneration.TowerTorusBaseData
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticBasis

/-!
# The fixed normalized first-kind basis for a marked pair of the extended torus atlas

The analogue of `PairZeroFibreMarking1AnalyticBasis` for a marked pair `M : PairSpec b hb d` of
`torusAtlasR b hb d`:

* `baseDWR`: the differential `dW` on the extended atlas (coefficient `scaleR i`), whose
  restriction to the exterior is `oneDiffQ M`;
* `extQuotQ ω f`: `ω / dW` on the whole torus (on the deleted disks `f k / ε`), constant by
  Liouville (`extQuotQ_const`) for a regular exterior differential;
* **`torusFirstKindBasisQ M : FixedNormalizedFirstKindBasis M.B (torusAtlasR b hb d) M.e₁ M.e₂
  (fun _ => 1) (fun _ => aChainQ M)`**.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.PairTower

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-- The base differential `dW` on the extended torus atlas. -/
def baseDWR : Differential (torusAtlasR b hb d) ℂ :=
  ⟨fun i _ => scaleR b d i, fun _ => differentiableOn_const _, fun i j z hz => by
    change scaleR b d i = deriv (transition (chartR b hb d) i j) z • scaleR b d j
    rw [transitionR_deriv b hb d i j hz, smul_eq_mul]
    have := scaleR_ne_zero b hb d j
    field_simp⟩

@[simp] theorem coefficient_baseDWR (i : IdxR d) (z : ℂ) :
    coefficient (baseDWR b hb d) i z = scaleR b d i := rfl

variable {b hb d}
variable (M : PairSpec b hb d)

theorem restrict_baseDWR :
    restrict (baseDWR b hb d) (extQ M) M.B.exterior_nonempty = oneDiffQ M := by
  apply Subtype.ext
  funext i z
  change scaleR b d i = scaleR b d i * 1
  rw [mul_one]

theorem aChainQ_baseDWR :
    (aChainQ M).integral (restrict (baseDWR b hb d) (extQ M) M.B.exterior_nonempty) = 1 := by
  rw [restrict_baseDWR]
  exact aChainQ_oneDiff M

/-! ### Exterior coefficients -/

theorem extChartQ_apply (i : IdxR d) (x : extQ M) :
    (extAtlasQ M).chart i x = chartR b hb d i x := rfl

theorem extChartQ_mem_source {i : IdxR d} {x : extQ M}
    (hx : (x : FlatTorus) ∈ (chartR b hb d i).source) :
    x ∈ ((extAtlasQ M).chart i).source := by
  change x ∈ ((chartR b hb d i).subtypeRestr M.B.exterior_nonempty).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact hx

/-- The covector law of an exterior differential, in flat form. -/
theorem ext_coeff_relQ (ω : Differential (extAtlasQ M) ℂ) (x : extQ M) {i j : IdxR d}
    (hi : (x : FlatTorus) ∈ (chartR b hb d i).source)
    (hj : (x : FlatTorus) ∈ (chartR b hb d j).source) :
    coefficient ω i (chartR b hb d i x) / scaleR b d i =
      coefficient ω j (chartR b hb d j x) / scaleR b d j := by
  have hxi := extChartQ_mem_source M hi
  have hxj := extChartQ_mem_source M hj
  set z := (extAtlasQ M).chart i x
  have hz : z ∈ (transition (extAtlasQ M).chart i j).source := by
    refine ⟨((extAtlasQ M).chart i).map_source hxi, ?_⟩
    change ((extAtlasQ M).chart i).symm z ∈ ((extAtlasQ M).chart j).source
    rw [((extAtlasQ M).chart i).left_inv hxi]
    exact hxj
  have hTz : transition (extAtlasQ M).chart i j z = chartR b hb d j x := by
    change (extAtlasQ M).chart j (((extAtlasQ M).chart i).symm z) = _
    rw [((extAtlasQ M).chart i).left_inv hxi]
    rfl
  obtain ⟨hT, -, hev⟩ := openAtlasR_transition b hb d M.B.exterior_nonempty hz
  have h := coefficient_transform ω i j hz
  rw [hev.deriv_eq, transitionR_deriv b hb d i j hT, hTz, smul_eq_mul] at h
  change coefficient ω i (chartR b hb d i x) = _ at h
  rw [h]
  have := scaleR_ne_zero b hb d i
  have := scaleR_ne_zero b hb d j
  field_simp

/-! ### The function `ω / dW` on the torus -/

variable (b hb d) in
/-- A chart of the extended atlas around every point. -/
def ptChartR (p : FlatTorus) : IdxR d := .inl (PairZero.torusPtChart b hb p)

variable (b hb d) in
theorem ptChartR_mem (p : FlatTorus) : p ∈ (chartR b hb d (ptChartR b hb d p)).source :=
  PairZero.torusPtChart_mem b hb p

variable (ω : Differential (extAtlasQ M) ℂ) (f : Fin 2 → ℂ → ℂ)

open scoped Classical in
/-- `ω / dW` on the exterior; on the deleted disks `f k / ε`. -/
def extQuotQ (p : FlatTorus) : ℂ :=
  if p ∈ extQ M then
    coefficient ω (ptChartR b hb d p) (chartR b hb d (ptChartR b hb d p) p) /
      scaleR b d (ptChartR b hb d p)
  else if p ∈ M.B.first.source then
    f 0 (M.B.first p) / eps b
  else f 1 (M.B.second p) / eps b

theorem extQuotQ_ext {p : FlatTorus} (hp : p ∈ extQ M) {i : IdxR d}
    (hi : p ∈ (chartR b hb d i).source) :
    extQuotQ M ω f p = coefficient ω i (chartR b hb d i p) / scaleR b d i := by
  rw [extQuotQ, if_pos hp]
  exact ext_coeff_relQ M ω ⟨p, hp⟩ (ptChartR_mem b hb d p) hi

/-- The regularity hypotheses of `RegularFixedExterior`, unpacked. -/
structure RegHypQ : Prop where
  first : ∀ x : extQ M, (x : FlatTorus) ∈ M.B.first.source →
    ‖M.B.first x‖ < 1 → coefficient ω M.e₁ (M.B.first x) = f 0 (M.B.first x)
  second : ∀ x : extQ M, (x : FlatTorus) ∈ M.B.second.source →
    ‖M.B.second x‖ < 1 → coefficient ω M.e₂ (M.B.second x) = f 1 (M.B.second x)

variable {ω f}

theorem extQuotQ_first (hreg : RegHypQ M ω f) {p : FlatTorus}
    (hp : p ∈ M.B.first.source) (hn : ‖M.B.first p‖ < 1) :
    extQuotQ M ω f p = f 0 (M.B.first p) / eps b := by
  by_cases he : p ∈ extQ M
  · have hp' : p ∈ (chartR b hb d M.e₁).source := by rw [← M.first_eq]; exact hp
    rw [extQuotQ_ext M ω f he hp', M.scale₁, ← M.first_eq]
    exact congrArg (· / (eps b : ℂ)) (hreg.first ⟨p, he⟩ hp hn)
  · rw [extQuotQ, if_neg he, if_pos hp]

theorem extQuotQ_second (hreg : RegHypQ M ω f) {p : FlatTorus}
    (hp : p ∈ M.B.second.source) (hn : ‖M.B.second p‖ < 1) :
    extQuotQ M ω f p = f 1 (M.B.second p) / eps b := by
  by_cases he : p ∈ extQ M
  · have hp' : p ∈ (chartR b hb d M.e₂).source := by rw [← M.second_eq]; exact hp
    rw [extQuotQ_ext M ω f he hp', M.scale₂, ← M.second_eq]
    exact congrArg (· / (eps b : ℂ)) (hreg.second ⟨p, he⟩ hp hn)
  · have hp1 : p ∉ M.B.first.source := fun h =>
      Set.disjoint_left.mp M.B.disjoint h hp
    rw [extQuotQ, if_neg he, if_neg hp1]

/-- **Local holomorphic representation** of `ω / dW` in some chart around every point. -/
theorem extQuotQ_local (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) (p : FlatTorus) :
    ∃ (i : IdxR d) (φ : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ p ∈ (chartR b hb d i).source ∧
      chartR b hb d i p ∈ V ∧ DifferentiableOn ℂ φ V ∧
      ∀ q ∈ (chartR b hb d i).source, chartR b hb d i q ∈ V →
        extQuotQ M ω f q = φ (chartR b hb d i q) := by
  by_cases hp : p ∈ extQ M
  · set i := ptChartR b hb d p
    have hpi := ptChartR_mem b hb d p
    refine ⟨i, fun z => coefficient ω i z / scaleR b d i,
      (chartR b hb d i).target ∩ (chartR b hb d i).symm ⁻¹' (extQ M : Set FlatTorus),
      (chartR b hb d i).isOpen_inter_preimage_symm (extQ M).isOpen, hpi,
      ⟨(chartR b hb d i).map_source hpi, by
        simp only [mem_preimage, (chartR b hb d i).left_inv hpi]; exact hp⟩, ?_, ?_⟩
    · intro z hz
      have hsrc : (chartR b hb d i).symm z ∈ (chartR b hb d i).source :=
        (chartR b hb d i).map_target hz.1
      let x : extQ M := ⟨(chartR b hb d i).symm z, hz.2⟩
      have hzx : z = (extAtlasQ M).chart i x := by
        rw [extChartQ_apply]; exact ((chartR b hb d i).right_inv hz.1).symm
      have hxt : z ∈ ((extAtlasQ M).chart i).target := by
        rw [hzx]; exact ((extAtlasQ M).chart i).map_source (extChartQ_mem_source M hsrc)
      have hext : ((extAtlasQ M).chart i).target ∈ 𝓝 z :=
        ((extAtlasQ M).chart i).open_target.mem_nhds hxt
      exact (((coefficient_holomorphic ω i).differentiableAt hext).div_const _).differentiableWithinAt
    · intro q hq hqV
      have hqe : q ∈ extQ M := by
        have := hqV.2
        simp only [mem_preimage, (chartR b hb d i).left_inv hq] at this
        exact this
      exact extQuotQ_ext M ω f hqe hq
  · have hp' : p ∈ deletedDisk M.B.first ∪ deletedDisk M.B.second := by
      by_contra h
      exact hp h
    rcases hp' with h1 | h2
    · obtain ⟨hs, hn⟩ := PairZero.mem_deletedDisk_norm M.B.first_disk h1
      refine ⟨M.e₁, fun z => f 0 z / eps b, Metric.ball 0 1,
        Metric.isOpen_ball, by rw [← M.first_eq]; exact hs, by rw [← M.first_eq]; simpa using hn,
        (hf 0).div_const _, ?_⟩
      intro q hq hqV
      rw [← M.first_eq] at hq hqV ⊢
      exact extQuotQ_first M hreg hq (by simpa using hqV)
    · obtain ⟨hs, hn⟩ := PairZero.mem_deletedDisk_norm M.B.second_disk h2
      refine ⟨M.e₂, fun z => f 1 z / eps b, Metric.ball 0 1,
        Metric.isOpen_ball, by rw [← M.second_eq]; exact hs, by rw [← M.second_eq]; simpa using hn,
        (hf 1).div_const _, ?_⟩
      intro q hq hqV
      rw [← M.second_eq] at hq hqV ⊢
      exact extQuotQ_second M hreg hq (by simpa using hqV)

theorem chartR_nhds {i : IdxR d} {V : Set ℂ} (hV : IsOpen V) {p : FlatTorus}
    (hp : p ∈ (chartR b hb d i).source) (hpV : chartR b hb d i p ∈ V) :
    (chartR b hb d i).source ∩ chartR b hb d i ⁻¹' V ∈ 𝓝 p :=
  ((chartR b hb d i).isOpen_inter_preimage hV).mem_nhds ⟨hp, hpV⟩

theorem extQuotQ_continuous (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) : Continuous (extQuotQ M ω f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, φ, V, hV, hp, hpV, hφ, hrep⟩ := extQuotQ_local M hreg hf p
  have hev : extQuotQ M ω f =ᶠ[𝓝 p] fun q => φ (chartR b hb d i q) := by
    filter_upwards [chartR_nhds hV hp hpV] with q hq
    exact hrep q hq.1 hq.2
  refine ContinuousAt.congr ?_ hev.symm
  exact ((hφ.differentiableAt (hV.mem_nhds hpV)).continuousAt).comp
    ((chartR b hb d i).continuousAt hp)

variable (b hb d) in
/-- Near `W`, `chart i ∘ proj` is affine. -/
theorem chartR_proj_eventually {i : IdxR d} {W : ℂ}
    (hp : proj b hb W ∈ (chartR b hb d i).source) :
    ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (chartR b hb d i).source ∧
      chartR b hb d i (proj b hb W') = (W' + (flatR b d i (chartR b hb d i (proj b hb W)) - W) -
        shiftR b d i) / scaleR b d i := by
  set c := fun W' => flatR b d i (chartR b hb d i (proj b hb W')) - W'
  have hU : ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (chartR b hb d i).source :=
    (continuous_proj b hb).continuousAt.preimage_mem_nhds
      ((chartR b hb d i).open_source.mem_nhds hp)
  have h1 : ContinuousAt (fun W' => chartR b hb d i (proj b hb W')) W :=
    ContinuousAt.comp (g := chartR b hb d i) ((chartR b hb d i).continuousAt hp)
      (continuous_proj b hb).continuousAt
  have hcont : ContinuousAt c W :=
    (ContinuousAt.comp (g := flatR b d i) (continuous_flatR b d i).continuousAt h1).sub
      continuousAt_id
  have hl : ∀ᶠ W' in 𝓝 W, c W' ∈ (lat b hb).lattice := by
    filter_upwards [hU] with W' hW'
    have := proj_flatR_chart b hb d i hW'
    exact (proj_eq_proj_iff b hb).mp this.symm
  have hconst := eventually_const_of_lat b hb hcont hl
  have hs := scaleR_ne_zero b hb d i
  filter_upwards [hU, hconst] with W' hW' hc
  refine ⟨hW', ?_⟩
  change _ = (W' + c W - shiftR b d i) / scaleR b d i
  rw [← hc]
  simp only [c, flatR]
  field_simp
  ring

theorem extQuotQ_proj_differentiable (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    Differentiable ℂ (fun W => extQuotQ M ω f (proj b hb W)) := by
  intro W
  obtain ⟨i, φ, V, hV, hp, hpV, hφ, hrep⟩ := extQuotQ_local M hreg hf (proj b hb W)
  have hφW := hφ.differentiableAt (hV.mem_nhds hpV)
  set c := flatR b d i (chartR b hb d i (proj b hb W)) - W
  have hcV : ∀ᶠ W' in 𝓝 W, chartR b hb d i (proj b hb W') ∈ V :=
    (ContinuousAt.comp (g := chartR b hb d i) ((chartR b hb d i).continuousAt hp)
      (continuous_proj b hb).continuousAt).preimage_mem_nhds (hV.mem_nhds hpV)
  have hev : (fun W' => extQuotQ M ω f (proj b hb W')) =ᶠ[𝓝 W]
      fun W' => φ ((W' + c - shiftR b d i) / scaleR b d i) := by
    filter_upwards [chartR_proj_eventually b hb d hp, hcV] with W' ⟨hW', heq⟩ hW'V
    rw [hrep _ hW' hW'V, heq]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hz0 : (W + c - shiftR b d i) / scaleR b d i = chartR b hb d i (proj b hb W) := by
    have hs := scaleR_ne_zero b hb d i
    simp only [c, flatR]
    field_simp
    ring
  have hd : DifferentiableAt ℂ φ ((W + c - shiftR b d i) / scaleR b d i) := by
    rw [hz0]; exact hφW
  exact hd.comp W (((differentiableAt_id.add_const _).sub_const _).div_const _)

/-- **Liouville on the torus**: `ω / dW` is constant. -/
theorem extQuotQ_const (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) (p : FlatTorus) :
    extQuotQ M ω f p = extQuotQ M ω f (proj b hb 0) := by
  have hbd : Bornology.IsBounded (range fun W => extQuotQ M ω f (proj b hb W)) := by
    refine (isCompact_range (extQuotQ_continuous M hreg hf)).isBounded.subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨_, rfl⟩
  have hp : proj b hb (flatR b d (ptChartR b hb d p) (chartR b hb d (ptChartR b hb d p) p)) = p :=
    proj_flatR_chart b hb d _ (ptChartR_mem b hb d p)
  rw [← hp]
  exact (extQuotQ_proj_differentiable M hreg hf).apply_eq_apply_of_bounded hbd _ _

/-- **Every regular exterior differential is a constant multiple of `dW`**. -/
theorem regular_coeff_eqQ (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) (i : IdxR d) {z : ℂ}
    (hz : z ∈ ((extAtlasQ M).chart i).target) :
    coefficient ω i z = extQuotQ M ω f (proj b hb 0) * scaleR b d i := by
  set x := ((extAtlasQ M).chart i).symm z
  have hx := ((extAtlasQ M).chart i).map_target hz
  have hxz : (extAtlasQ M).chart i x = z := ((extAtlasQ M).chart i).right_inv hz
  have hxs : (x : FlatTorus) ∈ (chartR b hb d i).source := by
    have := hx
    change x ∈ ((chartR b hb d i).subtypeRestr M.B.exterior_nonempty).source at this
    rw [OpenPartialHomeomorph.subtypeRestr_source] at this
    exact this
  have h := extQuotQ_ext M ω f x.2 hxs
  rw [extQuotQ_const M hreg hf] at h
  rw [extChartQ_apply] at hxz
  rw [hxz] at h
  rw [h]
  have := scaleR_ne_zero b hb d i
  field_simp

theorem regular_eq_smulQ (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    classOf _ ω = classOf _ (extQuotQ M ω f (proj b hb 0) • oneDiffQ M) := by
  rw [classOf_eq_iff]
  intro i z hz
  rw [regular_coeff_eqQ M hreg hf i hz]
  change _ = extQuotQ M ω f (proj b hb 0) * (scaleR b d i * 1)
  ring

theorem regular_aPeriodQ (hreg : RegHypQ M ω f)
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1)) :
    (aChainQ M).integral ω = extQuotQ M ω f (proj b hb 0) := by
  rw [← ChartChain.classIntegral_classOf, regular_eq_smulQ M hreg hf,
    ChartChain.classIntegral_classOf, ArithCoh.Theta.chartChain_integral_smul, aChainQ_oneDiff,
    mul_one]

/-- **The fixed normalized first-kind basis of a marked pair**, for its A-chain. -/
def torusFirstKindBasisQ :
    FixedNormalizedFirstKindBasis (ι := Unit) M.B (torusAtlasR b hb d) M.e₁ M.e₂ (fun _ => 1)
      (fun _ => aChainQ M) where
  form _ := baseDWR b hb d
  normalized a j := by
    rw [if_pos (Subsingleton.elim a j)]
    exact aChainQ_baseDWR M
  complete ω hreg i z hz := by
    obtain ⟨f, hf, h1, h2⟩ := hreg
    have hR : RegHypQ M ω f := ⟨h1, h2⟩
    rw [Fintype.sum_unique, regular_aPeriodQ M hR hf, regular_coeff_eqQ M hR hf i hz]
    rfl

/-- The same basis, typed for the seeds `torusSeedsQ M`. -/
def torusSeedsFirstKindBasisQ :
    FixedNormalizedFirstKindBasis M.B (torusAtlasR b hb d) M.e₁ M.e₂
      (torusSeedsQ M).oldSegments (torusSeedsQ M).oldA :=
  torusFirstKindBasisQ M

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
