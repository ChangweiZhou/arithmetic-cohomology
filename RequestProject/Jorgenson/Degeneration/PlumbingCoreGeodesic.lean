module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric
public import RequestProject.Jorgenson.Degeneration.ConformalGeodesic

/-! # The core geodesic in the actual grafted plumbing metric

The proof differentiates the actual metric density in a neighborhood of the
core. The core's affine-parameter geodesic equation is independent of the
fixed background, because that neighborhood has exactly the collar metric.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Cylinder

/-- The exact collar coefficient is stationary in log radius at the core. -/
theorem modelDensity_core_hasDerivAt (τ : Parameter) :
    HasDerivAt (modelDensity τ) 0 (-τ.logLength / 2) := by
  have hangle : -(Real.pi / τ.logLength) * (-τ.logLength / 2) = Real.pi / 2 := by
    field_simp [τ.logLength_pos.ne']
  have hs := ((hasDerivAt_id (-τ.logLength / 2)).const_mul (-(Real.pi / τ.logLength))).sin
  have hs' : HasDerivAt (fun s : ℝ => Real.sin (-(Real.pi / τ.logLength) * s)) 0
      (-τ.logLength / 2) := by
    simpa only [id_eq, hangle, Real.cos_pi_div_two, zero_mul] using hs
  have hi := (hasDerivAt_const (-τ.logLength / 2) (Real.pi / τ.logLength)).div hs'
    (by rw [hangle, Real.sin_pi_div_two]; norm_num)
  change HasDerivAt (fun s : ℝ =>
    (Real.pi / τ.logLength / Real.sin (-(Real.pi / τ.logLength) * s)) ^ 2) 0 _
  simpa using hi.pow 2

/-- First and second derivatives of the actual core parametrization. -/
theorem corePoint_second_deriv (τ : Parameter) (t : ℝ) :
    deriv (deriv (corePoint τ)) t = -((2 * Real.pi : ℝ) : ℂ) ^ 2 * corePoint τ t := by
  have h : deriv (corePoint τ) = fun t => corePoint τ t * ((2 * Real.pi : ℝ) * Complex.I) :=
    funext fun t => (corePoint_hasDerivAt τ t).deriv
  rw [h]
  convert ((corePoint_hasDerivAt τ t).mul_const ((2 * Real.pi : ℝ) * Complex.I)).deriv using 1
  linear_combination -(corePoint τ t * ((2 * Real.pi : ℝ) : ℂ) ^ 2) * Complex.I_mul_I

theorem corePoint_smooth (τ : Parameter) : ContDiff ℝ 2 (corePoint τ) := by
  have ha : ContDiff ℝ 2 (angularMode 1 0) := by
    unfold angularMode
    have hf : ContDiff ℝ 2 (fun t : ℝ => (frequency 1 0 * t : ℝ)) :=
      contDiff_const.mul contDiff_id
    have hc : ContDiff ℝ 2 (fun t : ℝ => ((frequency 1 0 * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hf
    exact (hc.mul contDiff_const).cexp
  exact contDiff_const.mul ha

/-- The logarithm of the grafted density agrees locally with the explicit
radial hyperbolic expression, for arbitrary background functions. -/
theorem core_log_density_eventually (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) :
    (fun z => Real.log (neckDensity τ A₁ A₂ z)) =ᶠ[𝓝 (corePoint τ t)]
      (fun z => Real.log (modelDensity τ (Real.log ‖z‖)) - 2 * Real.log ‖z‖) := by
  have hn : ∀ᶠ z in 𝓝 (corePoint τ t), z ∈ τ.neck :=
    τ.neck.isOpen.mem_nhds (corePoint_mem τ t)
  have h1 : ∀ᶠ z in 𝓝 (corePoint τ t), ‖z‖ < (1 / 4 : ℝ) :=
    (continuous_norm.continuousAt.eventually_lt_const
      (by simpa only [corePoint_norm] using τ.coreRadius_lt_quarter))
  have h2 : ∀ᶠ z in 𝓝 (corePoint τ t), ‖neckSwap τ z‖ < (1 / 4 : ℝ) :=
    ((neckSwap_hasDerivAt τ (corePoint_ne_zero τ t)).continuousAt.norm.eventually_lt_const
      (by simpa only [corePoint_swap_norm] using τ.coreRadius_lt_quarter))
  filter_upwards [hn, h1, h2] with z hz hz1 hz2
  rw [neckDensity_central τ A₁ A₂ hz hz1.le hz2.le, neckModelDensity,
    Real.log_div (modelDensity_pos τ (neck_log_mem τ hz)).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (by
        exact norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)))), Real.log_pow]
  ring

/-- The actual directional logarithmic derivative at a point of the core. -/
theorem core_log_density_directional (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) (v : ℂ) :
    HasDerivAt (fun s : ℝ => Real.log (neckDensity τ A₁ A₂ (corePoint τ t + s • v)))
      (-2 * inner ℝ (corePoint τ t) v / ‖corePoint τ t‖ ^ 2) 0 := by
  have hn := log_norm_directional (corePoint_ne_zero τ t) v
  have hm : HasDerivAt (fun s : ℝ => Real.log (modelDensity τ s)) 0
      (-τ.logLength / 2) := by
    simpa using (modelDensity_core_hasDerivAt τ).log
      (modelDensity_pos τ (by constructor <;> linarith [τ.logLength_pos])).ne'
  have hm' : HasDerivAt (fun s : ℝ => Real.log (modelDensity τ s)) 0
      (Real.log ‖corePoint τ t + (0 : ℝ) • v‖) := by
    simpa only [zero_smul, add_zero, corePoint_norm, Parameter.coreRadius_log] using hm
  have hl := (hm'.comp 0 hn).sub (hn.const_mul 2)
  have hp : ContinuousAt (fun s : ℝ => corePoint τ t + s • v) 0 := by fun_prop
  have he := (core_log_density_eventually τ A₁ A₂ t).comp_tendsto
    (by simpa only [zero_smul, add_zero] using hp.tendsto)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hl using 1
  simp
  ring

/-- The Christoffel coefficient of the actual graft at the core is -1/z. -/
theorem core_christoffel (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) :
    christoffel (neckDensity τ A₁ A₂) (corePoint τ t) = -(corePoint τ t)⁻¹ := by
  have hd (v : ℂ) := (core_log_density_directional τ A₁ A₂ t v).deriv
  change (((deriv (fun s : ℝ => Real.log
      (neckDensity τ A₁ A₂ (corePoint τ t + s • (1 : ℂ))))) 0 : ℂ) -
    Complex.I * ((deriv (fun s : ℝ => Real.log
      (neckDensity τ A₁ A₂ (corePoint τ t + s • Complex.I)))) 0 : ℂ)) / 2 = _
  rw [hd 1, hd Complex.I]
  have hi1 (z : ℂ) : inner ℝ z (1 : ℂ) = z.re := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have hiI (z : ℂ) : inner ℝ z Complex.I = z.im := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  rw [hi1, hiI]
  rw [Complex.inv_def]
  apply Complex.ext <;> simp [Complex.normSq_eq_norm_sq, -Complex.ofReal_mul,
    -Complex.ofReal_inv, -Complex.ofReal_pow] <;> ring

/-- The actual circle satisfies the affine-parameter geodesic equation in
the annular grafted metric; its parametrization is smooth and regular. -/
theorem core_geodesic_equation (τ : Parameter) (A₁ A₂ : ℂ → ℝ) :
    GeodesicEquation (neckDensity τ A₁ A₂) (corePoint τ) := by
  refine ⟨corePoint_smooth τ, fun t => ?_⟩
  rw [corePoint_second_deriv, (corePoint_hasDerivAt τ t).deriv, core_christoffel]
  have hz := corePoint_ne_zero τ t
  field_simp [hz]
  simp only [Complex.I_sq]
  ring

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

/-- The core of the constructed compact complex fiber is a geodesic of its
actual global smooth grafted metric, in the actual neck chart. -/
theorem coreCurve_geodesic (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    (graftedMetric B τ hfirst hsecond A).GeodesicInChart (Sum.inr ()) (coreCurve B τ) := by
  refine ⟨coreCurve_mem_metric_chart B τ, ?_⟩
  change GeodesicEquation (neckDensity τ (A.weight ⟨B.first, hfirst⟩)
    (A.weight ⟨B.second, hsecond⟩)) (coreCoordinate B τ)
  rw [coreCoordinate_eq]
  exact core_geodesic_equation τ _ _

/-- Lemma 3.6's ratio for the actual geodesic length of the grafted family.
The comparison input is discharged by the exact metric-length computation. -/
theorem graftedCoreLength_lemma_3_6 (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) {α : Type*} (F : Filter α) (τ : α → Parameter) :
    Tendsto (fun a => (2 * Real.pi / -Real.log (‖(τ a).value‖ ^ 2)) /
      graftedCoreLength B (τ a) hfirst hsecond A) F (𝓝 (1 / (2 * Real.pi))) := by
  apply Collar.lemma_3_6_ratio
  · exact Eventually.of_forall fun a => ⟨norm_pos_iff.mpr (τ a).nonzero,
      (τ a).small.trans (by norm_num)⟩
  · exact graftedCoreLength_hwolpert B hfirst hsecond A F τ

/-- The geodesic length tends to zero along every plumbing parameter
whose complex modulus tends to zero. -/
theorem graftedCoreLength_tendsto_zero (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun a => ‖(τ a).value‖) F (𝓝 0)) :
    Tendsto (fun a => graftedCoreLength B (τ a) hfirst hsecond A) F (𝓝 0) := by
  have hn : Tendsto (fun a => ‖(τ a).value‖) F (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ, Eventually.of_forall fun a => norm_pos_iff.mpr (τ a).nonzero⟩
  have hL : Tendsto (fun a => (τ a).logLength) F atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hn)
  have h := (hL.const_div_atTop Real.pi).const_mul (2 * Real.pi)
  simpa only [graftedCoreLength_exact, mul_zero] using h

end ArithCoh.Jorgenson.Degeneration.Plumbing
