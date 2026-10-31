module

public import RequestProject.Jorgenson.Degeneration.TatePlumbingTorus

/-!
# The Tate homeomorphism is biholomorphic; flat-metric conformal factor

`tateChart τ k := Φ ≫ torusChart k` are the pulled-back `torusAtlas (tateA τ) (tateB τ)` charts
on `Fiber tateBase τ`.

* `tate_fiberChart_transition_mem`: for every chart `c` of Codex's `fiberChartedSpace`
  (base charts on the exterior and the neck coordinate), `c.symm ≫ tateChart k` is holomorphic
  with holomorphic inverse. In every such chart the transition is locally
  `u ↦ Log(u/z)/(2πi) + const` (`u` = neck coordinate or affine coordinate of P¹), derivative
  `1/(2πi u)` (`tate_fiberChart_transition_hasDerivAt`).
* `tateChart_mem_maximalAtlas`: hence `tateChart k` lies in the maximal holomorphic atlas of the
  fiber (with `fiber_isManifold`).
* `tateFiberAtlas τ := finitePlumbingAtlas tateBase τ p1Atlas …` is Codex's fixed finite atlas;
  `tate_biholomorphic` / `tate_biholomorphic_symm`: all transitions between its charts and the
  pulled-back torus charts are in `complexGroupoid`, in both directions;
  `tateCombinedAtlas`: the union of the two atlases is one `FiniteHolAtlas`.
* Metric: the pullback of the flat `|dw|²` (weight 1 in `torusAtlas`) has weight
  `1/(4π²|u|²)` in the neck chart and in the affine chart of P¹
  (`tate_flat_pullback_weight`). Codex's grafted metric has weight `neckDensity τ A₁ A₂` in the
  neck chart, so grafted = `e^{2φ}` · flat with `e^{2φ} = 4π²|z|² · neckDensity τ A₁ A₂ z`
  (`tateConformalFactor`, `neckDensity_eq_factor_mul_flat`), which on the central band equals
  `4π² · modelDensity τ (log|z|)` (`tateConformalFactor_central`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### Local form of the torus charts -/

theorem torusChart_torusProj_locally (τ : Parameter) (k : Bool × Bool) {w : ℂ}
    (hw : torusProj τ w ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source) :
    ∃ c : ℂ, ∀ᶠ w' in 𝓝 w,
      torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (torusProj τ w') = w' + c := by
  rw [mem_torusChart_source] at hw
  obtain ⟨m, hm⟩ := circle_local_translation (offset k.1) hw.1
  obtain ⟨n, hn⟩ := circle_local_translation (offset k.2) hw.2
  have hc : ContinuousAt (tateCoord τ).symm w := (tateCoord τ).symm.continuous.continuousAt
  refine ⟨tateCoord τ ((m : ℝ), (n : ℝ)), ?_⟩
  filter_upwards [(continuous_fst.continuousAt.comp hc).eventually hm,
    (continuous_snd.continuousAt.comp hc).eventually hn] with w' hw1 hw2
  simp only [Function.comp_apply] at hw1 hw2
  rw [torusChart_apply]
  change tateCoord τ (circleChart (offset k.1) ((((tateCoord τ).symm w').1 : ℝ) : UnitAddCircle),
    circleChart (offset k.2) ((((tateCoord τ).symm w').2 : ℝ) : UnitAddCircle)) = _
  rw [hw1, hw2,
    show ((((tateCoord τ).symm w').1 + m, ((tateCoord τ).symm w').2 + n) : ℝ × ℝ) =
      (tateCoord τ).symm w' + ((m : ℝ), (n : ℝ)) from rfl,
    coordHomeo_add, Homeomorph.apply_symm_apply]

/-- In every torus chart, `tateE` is locally `u ↦ Log(u/z)/(2πi) + c`. -/
theorem torusChart_tateE_locally (τ : Parameter) (k : Bool × Bool) {z : ℂ} (hz : z ≠ 0)
    (hE : tateE τ z ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source) :
    ∃ c : ℂ, ∀ᶠ u in 𝓝 z,
      torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (tateE τ u) =
        Complex.log (u / z) / (2 * π * Complex.I) + c := by
  have h0 : tateE τ z = torusProj τ (localLift z z) := by
    rw [localLift_self hz]
    rfl
  rw [h0] at hE
  obtain ⟨c, hc⟩ := torusChart_torusProj_locally τ k hE
  refine ⟨Complex.log z / (2 * π * Complex.I) + c, ?_⟩
  filter_upwards [(localLift_continuousAt hz).tendsto.eventually hc, isOpen_ne.mem_nhds hz]
    with u hu hu0
  rw [tateE_local τ hz hu0]
  change torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (torusProj τ (localLift z u)) = _
  rw [hu, localLift]
  ring

/-- The model local function `u ↦ Log(αu/ζ)/(2πi) + c` at `z` with `αz = ζ`. -/
theorem logModel_props {α ζ z c : ℂ} (hζ : ζ ≠ 0) (h : α * z = ζ) :
    ContDiffAt ℂ ∞ (fun u => Complex.log (α * u / ζ) / (2 * π * Complex.I) + c) z ∧
      HasDerivAt (fun u => Complex.log (α * u / ζ) / (2 * π * Complex.I) + c)
        (α / ζ / (2 * π * Complex.I)) z := by
  have hf1 : α * z / ζ = 1 := by rw [h, div_self hζ]
  have hslit : α * z / ζ ∈ Complex.slitPlane := by rw [hf1]; exact Complex.one_mem_slitPlane
  have hd : HasDerivAt (fun u : ℂ => α * u / ζ) (α * 1 / ζ) z :=
    ((hasDerivAt_id z).const_mul α).div_const ζ
  constructor
  · have hc : ContDiffAt ℂ ∞ (fun u : ℂ => α * u / ζ) z :=
      (contDiff_const.mul contDiff_id).contDiffAt.div_const ζ
    exact (((Complex.contDiffAt_log hslit).comp z hc).div_const _).add contDiffAt_const
  · have hl := ((Complex.hasDerivAt_log hslit).comp z hd).div_const (2 * π * Complex.I)
    have := hl.add_const c
    convert this using 1
    rw [hf1]
    ring

/-- Holomorphy criterion: locally holomorphic with nonvanishing derivative, plus the
easy inverse function theorem. -/
theorem mem_complexGroupoid_of_local (T : OpenPartialHomeomorph ℂ ℂ)
    (h : ∀ z ∈ T.source, ∃ g : ℂ → ℂ, ∃ d : ℂ, d ≠ 0 ∧ (T : ℂ → ℂ) =ᶠ[𝓝 z] g ∧
      ContDiffAt ℂ ∞ g z ∧ HasDerivAt g d z) : T ∈ complexGroupoid := by
  have hT : ∀ z ∈ T.source, ContDiffAt ℂ ∞ T z ∧ ∃ d, d ≠ 0 ∧ HasDerivAt T d z := by
    intro z hz
    obtain ⟨g, d, hd, hg, hc, hder⟩ := h z hz
    exact ⟨hc.congr_of_eventuallyEq hg, d, hd, hder.congr_of_eventuallyEq hg⟩
  apply mem_complexGroupoid_of
  · intro z hz
    exact (hT z hz).1.contDiffWithinAt
  · intro a ha
    obtain ⟨hc, d, hd, hder⟩ := hT _ (T.map_target ha)
    exact (T.contDiffAt_symm_deriv hd ha hder hc).contDiffWithinAt

/-! ### Pulled-back torus charts -/

/-- The torus chart `k`, pulled back to the plumbing fiber along Φ. -/
def tateChart (τ : Parameter) (k : Bool × Bool) : OpenPartialHomeomorph (Fiber tateBase τ) ℂ :=
  (tateHomeomorph τ).toOpenPartialHomeomorph.trans (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k)

theorem tateChart_apply (τ : Parameter) (k : Bool × Bool) (p : Fiber tateBase τ) :
    tateChart τ k p = torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (tateMap τ p) := rfl

theorem mem_tateChart_source (τ : Parameter) (k : Bool × Bool) {p : Fiber tateBase τ} :
    p ∈ (tateChart τ k).source ↔
      tateMap τ p ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source := by
  simp [tateChart, tateHomeomorph_apply]

/-- Φ read in a fiber chart: `tateE (2u)` in a lifted base chart, `tateE u` in the neck chart. -/
def chartScale : tateBase.exterior ⊕ Unit → ℂ
  | .inl _ => 2
  | .inr _ => 1

theorem chartScale_ne_zero (i : tateBase.exterior ⊕ Unit) : chartScale i ≠ 0 := by
  cases i <;> simp [chartScale]

theorem tateMap_fiberChart_symm (τ : Parameter) (i : tateBase.exterior ⊕ Unit) {u : ℂ}
    (hu : u ∈ (fiberChart tateBase τ i).target) :
    tateMap τ ((fiberChart tateBase τ i).symm u) = tateE τ (chartScale i * u) ∧
      chartScale i * u ≠ 0 := by
  cases i with
  | inl x =>
    have hx : chartAt ℂ (x : ProjLine) = chartN := chartAt_finite (exterior_ne_infty x)
    simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_target] at hu
    rw [hx] at hu
    simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
      chartScale]
    rw [hx]
    let y := (chartN.subtypeRestr tateBase.exterior_nonempty).symm u
    have hy : (y : ProjLine) = (u : ProjLine) :=
      chartN.subtypeRestr_symm_apply tateBase.exterior_nonempty hu
    have hc : extCoord y = u := by rw [extCoord, hy, chartN_coe]
    change tateMap τ (exteriorInclusion tateBase τ y) = _ ∧ _
    rw [tateMap_exterior, hc]
    refine ⟨rfl, ?_⟩
    rw [← hc]
    exact mul_ne_zero two_ne_zero (extCoord_ne_zero y)
  | inr v =>
    simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at hu
    simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_apply,
      chartScale, one_mul]
    have he : (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm u = ⟨u, hu⟩ := by
      apply Subtype.ext
      exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv
        (by rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hu)
    rw [he, tateMap_neck]
    exact ⟨rfl, neck_ne_zero τ ⟨u, hu⟩⟩

/-- Local form of `c.symm ≫ tateChart k` for a fiber chart `c`. -/
theorem tate_fiberChart_transition_locally (τ : Parameter) (k : Bool × Bool)
    (i : tateBase.exterior ⊕ Unit) {z : ℂ}
    (hz : z ∈ ((fiberChart tateBase τ i).symm.trans (tateChart τ k)).source) :
    chartScale i * z ≠ 0 ∧ ∃ c : ℂ,
      ((fiberChart tateBase τ i).symm.trans (tateChart τ k) : ℂ → ℂ) =ᶠ[𝓝 z]
        fun u => Complex.log (chartScale i * u / (chartScale i * z)) / (2 * π * Complex.I) + c := by
  set c := fiberChart tateBase τ i
  have hz1 : z ∈ c.target := hz.1
  have hz2 : c.symm z ∈ (tateChart τ k).source := hz.2
  obtain ⟨hmap, hne⟩ := tateMap_fiberChart_symm τ i hz1
  rw [mem_tateChart_source, hmap] at hz2
  obtain ⟨c', hc'⟩ := torusChart_tateE_locally τ k hne hz2
  have hcont : ContinuousAt (fun u : ℂ => chartScale i * u) z :=
    (continuous_const.mul continuous_id).continuousAt
  refine ⟨hne, c', ?_⟩
  filter_upwards [hcont.tendsto.eventually hc', c.open_target.mem_nhds hz1] with u hu hut
  change torusChart (tateA τ) (tateB τ) (tateB_pos τ) k (tateMap τ (c.symm u)) = _
  rw [(tateMap_fiberChart_symm τ i hut).1]
  exact hu

theorem tate_fiberChart_transition_hasDerivAt (τ : Parameter) (k : Bool × Bool)
    (i : tateBase.exterior ⊕ Unit) {z : ℂ}
    (hz : z ∈ ((fiberChart tateBase τ i).symm.trans (tateChart τ k)).source) :
    HasDerivAt ((fiberChart tateBase τ i).symm.trans (tateChart τ k))
      (1 / (2 * π * Complex.I * z)) z := by
  obtain ⟨hne, c, hc⟩ := tate_fiberChart_transition_locally τ k i hz
  have hz0 : z ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨-, hd⟩ := logModel_props (c := c) hne rfl
  have := hd.congr_of_eventuallyEq hc
  convert this using 1
  field_simp [chartScale_ne_zero i, hz0, two_pi_I_ne_zero]

/-- **Holomorphic transitions.** Every chart of Codex's fiber atlas is holomorphically compatible
with every pulled-back torus chart. -/
theorem tate_fiberChart_transition_mem (τ : Parameter) (k : Bool × Bool)
    (i : tateBase.exterior ⊕ Unit) :
    (fiberChart tateBase τ i).symm.trans (tateChart τ k) ∈ complexGroupoid := by
  apply mem_complexGroupoid_of_local
  intro z hz
  obtain ⟨hne, c, hc⟩ := tate_fiberChart_transition_locally τ k i hz
  obtain ⟨hcd, hd⟩ := logModel_props (c := c) hne rfl
  refine ⟨_, _, ?_, hc, hcd, hd⟩
  exact div_ne_zero (div_ne_zero (chartScale_ne_zero i) hne) two_pi_I_ne_zero

theorem tateChart_mem_maximalAtlas (τ : Parameter) (k : Bool × Bool) :
    letI := fiberChartedSpace tateBase τ
    tateChart τ k ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
  letI := fiberChartedSpace tateBase τ
  intro e he
  obtain ⟨i, rfl⟩ := he
  have h := tate_fiberChart_transition_mem τ k i
  refine ⟨?_, h⟩
  have h' := complexGroupoid.symm h
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] using h'

/-! ### Against Codex's finite atlas -/

/-- Codex's fixed finite atlas of the plumbing fiber, for the base atlas `p1Atlas`. -/
def tateFiberAtlas (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) :=
  finitePlumbingAtlas tateBase τ p1Atlas p1Atlas_mem tateBase_first_mem tateBase_second_mem

theorem metricChart_mem_maximalAtlas (τ : Parameter) (i : BaseMetricIndex ProjLine ⊕ Unit) :
    letI := fiberChartedSpace tateBase τ
    metricChart tateBase τ i ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
  letI := fiberChartedSpace tateBase τ
  letI := fiber_isManifold tateBase τ tateBase_first_mem tateBase_second_mem
  cases i with
  | inl i =>
    exact OpenGluing.lifted_subtype_mem_maximalAtlas complexGroupoid (metricExterior_subset tateBase)
      tateBase.metricExterior_nonempty tateBase.exterior_nonempty (exterior_openEmbedding tateBase τ)
      i.val (lifted_base_chart_mem_maximalAtlas tateBase τ tateBase_first_mem tateBase_second_mem
        i.val i.property)
  | inr u =>
    apply complexGroupoid.subset_maximalAtlas
    exact Set.mem_range_self (Sum.inr ())

theorem tateFiberAtlas_mem (τ : Parameter) (i : (tateFiberAtlas τ).ι) :
    letI := fiberChartedSpace tateBase τ
    (tateFiberAtlas τ).chart i ∈ complexGroupoid.maximalAtlas (Fiber tateBase τ) :=
  metricChart_mem_maximalAtlas τ _

/-- **Φ is a biholomorphism** `(Fiber tateBase τ, tateFiberAtlas) → (FlatTorus, torusAtlas)`:
every chart transition `chart i ⁻¹ ≫ Φ ≫ torusChart k` is holomorphic. -/
theorem tate_biholomorphic (τ : Parameter) (i : (tateFiberAtlas τ).ι) (k : Bool × Bool) :
    ((tateFiberAtlas τ).chart i).symm.trans
      ((tateHomeomorph τ).toOpenPartialHomeomorph.trans
        ((torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).chart k)) ∈ complexGroupoid := by
  letI := fiberChartedSpace tateBase τ
  exact complexGroupoid.compatible_of_mem_maximalAtlas (tateFiberAtlas_mem τ i)
    (tateChart_mem_maximalAtlas τ k)

/-- The inverse direction: `torusChart k ⁻¹ ≫ Φ⁻¹ ≫ chart i` is holomorphic. -/
theorem tate_biholomorphic_symm (τ : Parameter) (i : (tateFiberAtlas τ).ι) (k : Bool × Bool) :
    ((torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).chart k).symm.trans
      ((tateHomeomorph τ).symm.toOpenPartialHomeomorph.trans ((tateFiberAtlas τ).chart i)) ∈
        complexGroupoid := by
  letI := fiberChartedSpace tateBase τ
  have h := complexGroupoid.compatible_of_mem_maximalAtlas (tateChart_mem_maximalAtlas τ k)
    (tateFiberAtlas_mem τ i)
  simpa only [tateChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    Homeomorph.symm_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_assoc] using h

/-- The torus atlas pulled back along Φ. -/
def tatePulledAtlas (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) where
  ι := Bool × Bool
  fintype := inferInstance
  chart := tateChart τ
  cover p := by
    obtain ⟨k, hk⟩ := (torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).cover (tateMap τ p)
    exact ⟨k, (mem_tateChart_source τ k).mpr hk⟩
  holo k l := by
    letI := fiberChartedSpace tateBase τ
    exact complexGroupoid.compatible_of_mem_maximalAtlas (tateChart_mem_maximalAtlas τ k)
      (tateChart_mem_maximalAtlas τ l)

/-- Codex's finite atlas and the pulled-back torus atlas form one holomorphic atlas. -/
def tateCombinedAtlas (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) where
  ι := (tateFiberAtlas τ).ι ⊕ (Bool × Bool)
  fintype := by letI := (tateFiberAtlas τ).fintype; infer_instance
  chart := Sum.elim (tateFiberAtlas τ).chart (tateChart τ)
  cover p := by
    obtain ⟨i, hi⟩ := (tateFiberAtlas τ).cover p
    exact ⟨Sum.inl i, hi⟩
  holo i j := by
    letI := fiberChartedSpace tateBase τ
    have hm : ∀ i : (tateFiberAtlas τ).ι ⊕ (Bool × Bool),
        Sum.elim (tateFiberAtlas τ).chart (tateChart τ) i ∈
          complexGroupoid.maximalAtlas (Fiber tateBase τ) := by
      rintro (i | k)
      · exact tateFiberAtlas_mem τ i
      · exact tateChart_mem_maximalAtlas τ k
    exact complexGroupoid.compatible_of_mem_maximalAtlas (hm i) (hm j)

/-! ### The flat metric in the plumbing charts; conformal factor -/

/-- Weight of the pulled-back flat metric `|dw|²` in the neck chart and in the affine chart of
P¹: `|dw/du|² = 1/(4π²|u|²)`. -/
def flatPullbackWeight (u : ℂ) : ℝ := 1 / (4 * π ^ 2 * ‖u‖ ^ 2)

theorem tate_flat_pullback_weight (τ : Parameter) (k : Bool × Bool)
    (i : tateBase.exterior ⊕ Unit) {z : ℂ}
    (hz : z ∈ ((fiberChart tateBase τ i).symm.trans (tateChart τ k)).source) :
    Complex.normSq (deriv ((fiberChart tateBase τ i).symm.trans (tateChart τ k)) z) * 1 =
      flatPullbackWeight z := by
  rw [(tate_fiberChart_transition_hasDerivAt τ k i hz).deriv, mul_one, Complex.normSq_eq_norm_sq,
    flatPullbackWeight, norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num
  ring

/-- `e^{2φ}` with grafted neck metric = `e^{2φ}` · pulled-back flat metric. -/
def tateConformalFactor (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (z : ℂ) : ℝ :=
  4 * π ^ 2 * ‖z‖ ^ 2 * neckDensity τ A₁ A₂ z

theorem neckDensity_eq_factor_mul_flat (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    neckDensity τ A₁ A₂ z = tateConformalFactor τ A₁ A₂ z * flatPullbackWeight z := by
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [tateConformalFactor, flatPullbackWeight]
  field_simp

/-- On the central band the conformal factor is radial: `4π² · modelDensity τ (log|z|)`. -/
theorem tateConformalFactor_central (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ∈ τ.neck)
    (h1 : ‖z‖ ≤ (1 / 4 : ℝ)) (h2 : ‖neckSwap τ z‖ ≤ (1 / 4 : ℝ)) :
    tateConformalFactor τ A₁ A₂ z = 4 * π ^ 2 * modelDensity τ (Real.log ‖z‖) := by
  have hp : 0 < ‖z‖ := (norm_nonneg τ.value).trans_lt hz.1
  rw [tateConformalFactor, neckDensity_central τ A₁ A₂ hz h1 h2, neckModelDensity]
  field_simp

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
