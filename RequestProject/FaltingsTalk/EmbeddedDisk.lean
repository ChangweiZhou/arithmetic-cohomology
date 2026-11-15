import RequestProject.FaltingsTalk.OmegaChange
import RequestProject.FaltingsTalk.DiskBoundReal

/-! # Faltings talk §3, M4(a): embedded unit disks in `X_σ` and the Arakelov norm of `dz`

An **embedded unit disk** at `x ∈ X_σ` is a chart `z : U ≅ {|z| < 1}` of the actual complex
fibre with `z(x) = 0`, holomorphically compatible (both ways) with every frame chart of the
repo's atlas. Its Arakelov log norm at `x` is
  `diskLogNorm ψ = Re R_A(x,x) + log |d z / d z_x|(x)`,
where `z_x = arakelovOmegaChart x` is the repo's coordinate at `x` and
`Re R_A(x,x) = log ‖dz_x‖_A(x)` (M1).

* `diskDeriv_ne_zero`: the derivative `dz/dz_x` at `x` is nonzero;
* `diskResidue_tendsto`: `|z(q)| / G_A(x,q) → exp (diskLogNorm ψ)` as `q → x`, the residue
  definition of `‖dz‖_A(x)` for the disk coordinate itself, so `diskLogNorm` is the Arakelov
  log norm of `dz` (not a stand-in);
* `chartDisk`: embedded unit disks exist at every point (a rescaled frame chart), so the
  statements quantified over disks are not vacuous.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance embeddedDiskTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ

/-- An embedded holomorphic unit disk centred at `x`: a chart `z` of `X_σ` onto `{|z| < 1}`
with `z(x) = 0`, holomorphically compatible in both directions with every frame chart. -/
structure EmbeddedUnitDisk (x : Pt) where
  chart : OpenPartialHomeomorph Pt ℂ
  mem_source : x ∈ chart.source
  center : chart x = 0
  target_eq : chart.target = Metric.ball 0 1
  holo_to : ∀ i : ComplexFibreLineFrameChartIndex C0 σ O,
    AnalyticOnNhd ℂ (chart.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O i))
      (chart.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O i)).source
  holo_from : ∀ i : ComplexFibreLineFrameChartIndex C0 σ O,
    AnalyticOnNhd ℂ ((complexFibreLineFrameChart C0 σ hSmooth O i).symm.trans chart)
      ((complexFibreLineFrameChart C0 σ hSmooth O i).symm.trans chart).source

variable {C σ hSmooth}

/-- `dz/dz_x` at `x`: the derivative of the transition from the repo's coordinate at `x`
to the disk coordinate. -/
def diskDeriv {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) : ℂ :=
  deriv ((arakelovOmegaChart C σ hSmooth x).symm.trans ψ.chart) (arakelovOmegaChart C σ hSmooth x x)

theorem diskTransition_mem {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    arakelovOmegaChart C σ hSmooth x x ∈ ((arakelovOmegaChart C σ hSmooth x).symm.trans ψ.chart).source := by
  have hx : x ∈ (arakelovOmegaChart C σ hSmooth x).source :=
    complexFibreLineFrameChart_mem_source C0 σ hSmooth O (complexFibreCanonicalUnitFrameChart C0 σ x)
  refine ⟨(arakelovOmegaChart C σ hSmooth x).map_source hx, ?_⟩
  change (arakelovOmegaChart C σ hSmooth x).symm (arakelovOmegaChart C σ hSmooth x x) ∈ ψ.chart.source
  rw [(arakelovOmegaChart C σ hSmooth x).left_inv hx]
  exact ψ.mem_source

theorem diskTransition_hasDerivAt {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    HasDerivAt ((arakelovOmegaChart C σ hSmooth x).symm.trans ψ.chart) (diskDeriv ψ)
      (arakelovOmegaChart C σ hSmooth x x) :=
  ((ψ.holo_from _ _ (diskTransition_mem ψ)).differentiableAt).hasDerivAt

/-- The disk coordinate is a genuine coordinate at `x`: `dz/dz_x ≠ 0`. -/
theorem diskDeriv_ne_zero {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) : diskDeriv ψ ≠ 0 := by
  set φ := arakelovOmegaChart C σ hSmooth x
  set k := φ.symm.trans ψ.chart
  have hw := diskTransition_mem ψ
  have hkt : k (φ x) ∈ k.target := k.map_source hw
  have hl : AnalyticAt ℂ k.symm (k (φ x)) := by
    have h := ψ.holo_to (complexFibreCanonicalUnitFrameChart C0 σ x)
    exact h _ hkt
  have hcomp := hl.differentiableAt.hasDerivAt.comp (φ x) (diskTransition_hasDerivAt ψ)
  have hid : (k.symm ∘ k) =ᶠ[𝓝 (φ x)] id :=
    Filter.eventually_of_mem (k.open_source.mem_nhds hw) (fun w hw' => k.left_inv hw')
  have h1 := hcomp.congr_of_eventuallyEq hid.symm
  have h2 := h1.unique (hasDerivAt_id (φ x))
  intro h0
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

/-- **The Arakelov log norm of the disk differential `dz` at the centre**, for the Green
function of `A`: `log ‖dz_x‖_A(x) + log |dz/dz_x|(x)`. -/
def diskLogNorm (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) : ℝ :=
  ((complexFibreLogRegularPart C0 σ hSmooth P A hConnected x).val x).re + Real.log ‖diskDeriv ψ‖

/-- **Residue characterization**: `|z(q)| / G_A(x, q) → exp (diskLogNorm ψ)` as `q → x`. -/
theorem diskResidue_tendsto (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    Tendsto (fun q : Pt => ‖ψ.chart q‖ /
        complexFibreMultiplicativeGreen C0 σ hSmooth P A hConnected x q)
      (𝓝[≠] x) (𝓝 (Real.exp (diskLogNorm P A hConnected ψ))) := by
  set φ := arakelovOmegaChart C σ hSmooth x
  set k := φ.symm.trans ψ.chart
  have hp : x ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C0 σ hSmooth O (complexFibreCanonicalUnitFrameChart C0 σ x)
  have hs : ∀ᶠ q in 𝓝[≠] x, q ∈ φ.source := nhdsWithin_le_nhds (φ.open_source.mem_nhds hp)
  have hφ : Tendsto φ (𝓝[≠] x) (𝓝[≠] (φ x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((φ.continuousAt hp).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hs, self_mem_nhdsWithin] with q hq hqp
    intro heq
    exact hqp (φ.injOn hq hp heq)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (diskTransition_hasDerivAt ψ)).norm
  have hk0 : k (φ x) = 0 := by
    change ψ.chart (φ.symm (φ x)) = 0
    rw [φ.left_inv hp, ψ.center]
  have h1 : Tendsto (fun q : Pt => ‖ψ.chart q‖ / ‖φ q - φ x‖) (𝓝[≠] x) (𝓝 ‖diskDeriv ψ‖) := by
    refine (hslope.comp hφ).congr' ?_
    filter_upwards [hs] with q hq
    simp only [Function.comp_apply, slope, vsub_eq_sub, norm_smul, norm_inv]
    rw [show k (φ x) = 0 from hk0, sub_zero]
    change ‖φ q - φ x‖⁻¹ * ‖ψ.chart (φ.symm (φ q))‖ = _
    rw [φ.left_inv hq, inv_mul_eq_div]
  have h2 := arakelovOmegaResidue_tendsto C σ hSmooth P A hConnected x
  have h3 := h1.mul h2
  have hval : ‖diskDeriv ψ‖ *
      Real.exp ((complexFibreLogRegularPart C0 σ hSmooth P A hConnected x).val x).re =
      Real.exp (diskLogNorm P A hConnected ψ) := by
    rw [diskLogNorm, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (diskDeriv_ne_zero ψ)), mul_comm]
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [hs, self_mem_nhdsWithin] with q hq hqx
  have hne : φ q - φ x ≠ 0 := sub_ne_zero.mpr (fun h => hqx (φ.injOn hq hp h))
  have hn : ‖φ q - φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [div_mul_div_comm, mul_comm ‖φ q - φ x‖, mul_div_mul_right _ _ hn]

/-! ### Existence: a rescaled frame chart is an embedded unit disk -/

/-- The affine chart `w ↦ (w − c)/ε` from `B(c, ε)` onto the unit disk. -/
def affineDiskChart (c : ℂ) (ε : ℝ) (hε : 0 < ε) : OpenPartialHomeomorph ℂ ℂ where
  toFun w := (w - c) / ε
  invFun z := c + ε * z
  source := Metric.ball c ε
  target := Metric.ball 0 1
  map_source' w hw := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rw [sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, div_lt_one hε]
    exact hw
  map_target' z hz := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [sub_zero] at hz
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_nonneg z]
  left_inv' w _ := by
    have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp; ring
  right_inv' z _ := by
    have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp; ring
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

theorem affineDiskChart_analytic (c : ℂ) (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    AnalyticAt ℂ (affineDiskChart c ε hε) z ∧ AnalyticAt ℂ (affineDiskChart c ε hε).symm z := by
  constructor
  · change AnalyticAt ℂ (fun w => (w - c) / (ε : ℂ)) z
    fun_prop
  · change AnalyticAt ℂ (fun w => c + (ε : ℂ) * w) z
    fun_prop

/-- **Embedded unit disks exist** at every point: the repo's frame chart at `x`, restricted to
a ball `B(z_x(x), ε)` inside its target and rescaled. -/
theorem exists_embeddedUnitDisk (x : Pt) : Nonempty (EmbeddedUnitDisk C σ hSmooth x) := by
  set φ := arakelovOmegaChart C σ hSmooth x
  have hp : x ∈ φ.source :=
    complexFibreLineFrameChart_mem_source C0 σ hSmooth O (complexFibreCanonicalUnitFrameChart C0 σ x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hp)
  set a := affineDiskChart (φ x) ε hε
  let ψ := φ.trans a
  have hfun : ∀ i : ComplexFibreLineFrameChartIndex C0 σ O,
      (ψ.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O i) : ℂ → ℂ) =
        (φ.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O i)) ∘ a.symm := by
    intro i; simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm, ψ]; rfl
  have hfun' : ∀ i : ComplexFibreLineFrameChartIndex C0 σ O,
      ((complexFibreLineFrameChart C0 σ hSmooth O i).symm.trans ψ : ℂ → ℂ) =
        a ∘ ((complexFibreLineFrameChart C0 σ hSmooth O i).symm.trans φ) := by
    intro i; simp only [OpenPartialHomeomorph.coe_trans, ψ]; rfl
  refine ⟨⟨ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hp, Metric.mem_ball_self hε⟩
  · change (φ x - φ x) / (ε : ℂ) = 0
    simp
  · apply Set.Subset.antisymm (fun z hz => hz.1)
    intro z hz
    refine ⟨hz, ?_⟩
    exact hball (a.map_target hz)
  · intro i z hz
    rw [hfun i]
    have hz' : a.symm z ∈ (φ.symm.trans (complexFibreLineFrameChart C0 σ hSmooth O i)).source :=
      ⟨hz.1.2, hz.2⟩
    exact (complexFibreLineFrameChart_transition_analyticOnNhd C0 σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C0 σ x) i _ hz').comp
      (affineDiskChart_analytic (φ x) ε hε z).2
  · intro i z hz
    rw [hfun' i]
    have hz' : z ∈ ((complexFibreLineFrameChart C0 σ hSmooth O i).symm.trans φ).source :=
      ⟨hz.1, hz.2.1⟩
    exact (affineDiskChart_analytic (φ x) ε hε _).1.comp
      (complexFibreLineFrameChart_transition_analyticOnNhd C0 σ hSmooth O i
        (complexFibreCanonicalUnitFrameChart C0 σ x) _ hz')

end ArithCoh.FaltingsTalk
