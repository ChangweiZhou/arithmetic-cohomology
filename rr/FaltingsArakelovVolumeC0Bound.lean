import FaltingsArakelovVolumeJointRegularity
import RequestProject.Analysis.PlanarElliptic.C0Estimate

/-! # MJR (1): the uniform `C⁰` a-priori estimate for `Δ_F` (route S)

`arakelovScalarC0Estimate_of_connected : ArakelovScalarC0Estimate C σ hSmooth P A`, for an
arbitrary smooth area density `A`, under preconnectedness of `X_σ` (without it the estimate is
false: a locally constant mean-zero `t` has `Δ_F t = 0`).

Route S (FRR_ROADMAP_NOETHER.md §1b):
1. `arakelovScalarGreenOperator_norm_le`: `‖𝒢 f‖ ≤ γ⁻¹ ‖f‖` (Parseval in the eigenbasis and the
   spectral gap `γ`); hence `‖t‖_{L²} ≤ γ⁻¹ ‖Δ_F t‖_{L²}` for smooth mean-zero `t`
   (`arakelovSmoothScalar_L2_le`, via `arakelovScalarGreenOperator_of_graph`).
2. `‖t‖_{L¹(μ)} ≤ K ‖t‖_{L²}` and `‖Δ_F t‖_{L²} ≤ K' sup |Δ_F t|` (finite measure).
3. In the chart disc of radius `δ_i` around every point (the discs of
   `arakelovSmoothingKernels`), `Δ_Euclid t = -2πA Δ_F t`, and the planar bound
   `ArithCoh.PlanarElliptic.abs_le_of_laplacian_bound` (applied to a bump-cut real and imaginary
   part) gives `|t| ≤ c₁ ‖t‖_{L¹(disc)} + c₂ B`; the disc `L¹` norm is at most
   `m_i⁻¹ ‖t‖_{L¹(μ)}` with `m_i` the lower bound of the density.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology InnerProductSpace ContDiff ENNReal Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Planar part -/

/-- A bump-cut real component of a function that is `C²` on a neighbourhood of the bump's
support is globally `C²`. -/
theorem arakelovC0_bump_mul_contDiff {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z) {a : ℂ} (χ : ContDiffBump a)
    (hχ : closedBall a χ.rOut ⊆ U) (ℓ : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ 2 (fun z => χ z * ℓ (f z)) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ U
  · exact (χ.contDiff.contDiffAt).mul (ℓ.contDiff.contDiffAt.comp z (hf z hz))
  · have hzt : z ∉ tsupport (χ : ℂ → ℝ) := by
      rw [χ.tsupport_eq]; exact fun h => hz (hχ h)
    have h0 : (χ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzt
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with w hw
    simp only [hw, Pi.zero_apply, zero_mul]

/-- One real component of the planar `C⁰` estimate, for a function only `C²` on an open set. -/
theorem arakelovC0_chart_component {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z) {a : ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hsub : closedBall a δ ⊆ U)
    (hM : ∀ z ∈ closedBall a δ, ‖localEuclideanLaplacian f z‖ ≤ M)
    (hint : IntegrableOn (fun z => ‖f z‖) (ball a (δ / 2)))
    (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ∀ w, |ℓ w| ≤ ‖w‖) :
    |ℓ (f a)| ≤ 4 / (Real.pi * (δ / 2) ^ 2) * (∫ z in ball a (δ / 2), ‖f z‖) +
      M * (δ / 2) ^ 2 / 8 := by
  let χ : ContDiffBump a := ⟨3 * δ / 4, δ, by positivity, by linarith⟩
  let u : ℂ → ℝ := fun z => χ z * ℓ (f z)
  have hu : ContDiff ℝ 2 u := arakelovC0_bump_mul_contDiff hf χ hsub ℓ
  have heq : ∀ z ∈ ball a (3 * δ / 4), u z = ℓ (f z) := fun z hz => by
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp only [u, h1, one_mul]
  have hR : (0 : ℝ) < δ / 2 := by positivity
  have hlap : ∀ z ∈ closedBall a (δ / 2), |Laplacian.laplacian u z| ≤ M := by
    intro z hz
    have hzb : z ∈ ball a (3 * δ / 4) := by
      rw [mem_closedBall] at hz; rw [mem_ball]; linarith
    have hev : u =ᶠ[𝓝 z] (ℓ ∘ f) := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw using heq w hw
    have hzU : z ∈ U := hsub (closedBall_subset_closedBall (by linarith) hz)
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
      (hf z hzU).laplacian_CLM_comp_left, Function.comp_apply,
      ← chartClassical_laplacian_eq_mathlib]
    exact (hℓ _).trans (hM z (closedBall_subset_closedBall (by linarith) hz))
  have ha : a ∈ ball a ((δ / 2) / 2) := mem_ball_self (by positivity)
  have h := ArithCoh.PlanarElliptic.abs_le_of_laplacian_bound hu hR hlap ha
  rw [heq a (mem_ball_self (by positivity))] at h
  refine h.trans ?_
  have hmono : (∫ z in ball a (δ / 2), |u z|) ≤ ∫ z in ball a (δ / 2), ‖f z‖ := by
    refine setIntegral_mono_on ?_ hint measurableSet_ball fun z hz => ?_
    · refine (hu.continuous.abs.continuousOn.integrableOn_compact
        (isCompact_closedBall a (δ / 2))).mono_set ball_subset_closedBall
    · have hzb : z ∈ ball a (3 * δ / 4) := by
        rw [mem_ball] at hz ⊢; linarith
      rw [heq z hzb]; exact hℓ _
  have h4 : 0 ≤ 4 / (Real.pi * (δ / 2) ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left hmono h4]

/-- **Planar `C⁰` estimate for complex functions `C²` on an open set.** -/
theorem arakelovC0_chart_local {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z) {a : ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hsub : closedBall a δ ⊆ U)
    (hM : ∀ z ∈ closedBall a δ, ‖localEuclideanLaplacian f z‖ ≤ M)
    (hint : IntegrableOn (fun z => ‖f z‖) (ball a (δ / 2))) :
    ‖f a‖ ≤ 2 * (4 / (Real.pi * (δ / 2) ^ 2) * (∫ z in ball a (δ / 2), ‖f z‖) +
      M * (δ / 2) ^ 2 / 8) := by
  have hre := arakelovC0_chart_component hf hδ hsub hM hint Complex.reCLM
    (fun w => Complex.abs_re_le_norm w)
  have him := arakelovC0_chart_component hf hδ hsub hM hint Complex.imCLM
    (fun w => Complex.abs_im_le_norm w)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have := Complex.norm_le_abs_re_add_abs_im (f a)
  linarith

/-! ### The spectral `L²` bound -/

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovC0PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovC0PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovC0PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A)
local notation "𝒢" => arakelovScalarGreenOperator C σ hSmooth P A
local notation "Bs" => arakelovScalarEigenbasis C σ hSmooth P A
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "Φ" i => complexFibreLineFrameChart C σ hSmooth O (Subtype.val i)

/-- Parseval in the eigenbasis. -/
theorem arakelovScalarEigenbasis_parseval (x : E) :
    HasSum (fun a => ‖⟪Bs a, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := ((Bs).hasSum_inner_mul_inner x x).mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at h
  convert h using 1
  · funext a
    rw [← inner_conj_symm (Bs a) x, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.norm_conj]
  · exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm

/-- The eigen-coefficients of `𝒢 f`. -/
theorem arakelovScalarGreenOperator_coeff (f : E) (b : ArakelovScalarIndex C σ hSmooth P A) :
    ⟪Bs b, 𝒢 f⟫_ℂ =
      -((arakelovFaltingsEigenvalue C σ hSmooth P A b : ℝ) : ℂ)⁻¹ * ⟪Bs b, f⟫_ℂ := by
  have h := (arakelovScalarGreenOperator_hasSum C σ hSmooth P A f).mapL (innerSL ℂ (Bs b))
  have h1 := h.unique (hasSum_single b fun b' hb' => by
    rw [innerSL_apply_apply, inner_smul_right, (Bs).orthonormal.2 (Ne.symm hb'), mul_zero])
  rw [innerSL_apply_apply, innerSL_apply_apply, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one ((Bs).orthonormal.1 b), mul_one] at h1
  exact h1

/-- **`‖𝒢 f‖ ≤ γ⁻¹ ‖f‖`** for a spectral gap `γ`. -/
theorem arakelovScalarGreenOperator_norm_le {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ a : ArakelovScalarIndex C σ hSmooth P A,
      arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ∨
        γ ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a) (f : E) :
    ‖𝒢 f‖ ≤ γ⁻¹ * ‖f‖ := by
  have h1 := arakelovScalarEigenbasis_parseval C σ hSmooth P A (𝒢 f)
  have h2 := (arakelovScalarEigenbasis_parseval C σ hSmooth P A f).mul_left (γ⁻¹ ^ 2)
  have hle : ‖𝒢 f‖ ^ 2 ≤ γ⁻¹ ^ 2 * ‖f‖ ^ 2 := by
    refine hasSum_le (fun a => ?_) h1 h2
    rw [arakelovScalarGreenOperator_coeff, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rcases hgap a with h0 | hγa
    · rw [h0, abs_zero, inv_zero]; exact (inv_pos.mpr hγ).le
    · rw [abs_of_pos (hγ.trans_le hγa)]; exact inv_anti₀ hγ hγa
  have hγ' : 0 ≤ γ⁻¹ * ‖f‖ := by positivity
  rw [← mul_pow] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hγ' two_ne_zero).mp hle

/-- **The spectral `L²` bound**: `‖t‖_{L²} ≤ γ⁻¹ ‖Δ_F t‖_{L²}` for smooth mean-zero `t`. -/
theorem arakelovSmoothScalar_L2_le (hConnected : PreconnectedSpace Pt) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ a : ArakelovScalarIndex C σ hSmooth P A,
      arakelovFaltingsEigenvalue C σ hSmooth P A a = 0 ∨
        γ ≤ arakelovFaltingsEigenvalue C σ hSmooth P A a)
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) (ht : (∫ p, t.val p ∂μA) = 0) :
    ‖J t‖ ≤ γ⁻¹ * ‖J (LF t)‖ := by
  have hNperp := complexFibreScalarPositiveKernel_orthogonal_eq_meanZero C σ hSmooth P A hConnected
  have huN : J t ∈ complexFibreScalarPositiveKernelComplement C σ hSmooth P A := by
    change J t ∈ (complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ
    rw [hNperp, complexFibreScalarAreaMeanZero_mem,
      integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t)]
    exact ht
  have hfN : J (LF t) ∈ complexFibreScalarPositiveKernelComplement C σ hSmooth P A := by
    change J (LF t) ∈ (complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ
    rw [hNperp, complexFibreScalarAreaMeanZero_mem]
    rw [integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A (LF t))]
    change (∫ p, (2 / (Real.pi : ℂ)) *
      (complexFibreSmoothScalarLaplacian C σ hSmooth A t).val p ∂μA) = 0
    rw [integral_const_mul, complexFibreSmoothScalarLaplacian_integral_zero, mul_zero]
  set k : ℂ := ((Real.pi / 2 : ℝ) : ℂ) with hk
  have hk2 : k * (2 / (Real.pi : ℂ)) = 1 := by
    rw [hk]; push_cast
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hgraph : (J t, k • J (LF t)) ∈ (complexFibreScalarPositiveDbar C σ hSmooth P A).graph := by
    have h1 := complexFibreScalarPositiveDbar_smooth_faltings C σ hSmooth P A t
    have h2 : complexFibreScalarPositiveDbar C σ hSmooth P A
        ⟨J t, complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A t⟩ =
        k • J (LF t) := by
      rw [← h1, smul_smul, hk2, one_smul]
    have h3 := (complexFibreScalarPositiveDbar C σ hSmooth P A).mem_graph
      ⟨J t, complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A t⟩
    rw [h2] at h3
    exact h3
  have hG : 𝒢 (J (LF t)) = -(J t) :=
    arakelovScalarGreenOperator_of_graph C σ hSmooth P A _ hfN _ huN hgraph
  calc ‖J t‖ = ‖𝒢 (J (LF t))‖ := by rw [hG, norm_neg]
    _ ≤ γ⁻¹ * ‖J (LF t)‖ := arakelovScalarGreenOperator_norm_le C σ hSmooth P A hγ hgap _

/-! ### `L¹ ≤ L²` and `L² ≤ sup` on the finite measure `μ_A` -/

/-- `∫ ‖t‖ dμ_A ≤ K ‖t‖_{L²}`. -/
theorem arakelovSmoothScalar_L1_le_L2 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (∫ p, ‖t.val p‖ ∂μA) ≤ K * ‖J t‖ := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set e : ℝ≥0∞ := (μA univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with he
  have hefin : e ≠ ⊤ := by
    rw [he]
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    norm_num
  refine ⟨e.toReal, ENNReal.toReal_nonneg, fun t => ?_⟩
  have hm : AEStronglyMeasurable t.val μA :=
    (complexFibreSmoothScalar_continuous C σ hSmooth t).aestronglyMeasurable
  have hmem : MemLp t.val 2 μA := complexFibreSmoothScalar_memLp C σ hSmooth P A t
  rw [integral_norm_eq_lintegral_enorm hm, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def,
    eLpNorm_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t)]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μA) (p := 1) (q := 2)
    (by norm_num) hm
  rw [← he] at h
  calc (eLpNorm t.val 1 μA).toReal ≤ (eLpNorm t.val 2 μA * e).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hmem.eLpNorm_ne_top hefin) h
    _ = e.toReal * (eLpNorm t.val 2 μA).toReal := by rw [ENNReal.toReal_mul, mul_comm]

/-- `‖Δ_F t‖_{L²} ≤ K' sup |Δ_F t|`. -/
theorem arakelovSmoothScalar_L2_le_sup :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : complexFibreSmoothScalarSubmodule C σ hSmooth) (B : ℝ), 0 ≤ B →
      (∀ q, ‖s.val q‖ ≤ B) → ‖J s‖ ≤ K * B := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  refine ⟨(measureUnivNNReal μA : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹, by positivity, fun s B hB hs => ?_⟩
  refine Lp.norm_le_of_ae_bound hB ?_
  filter_upwards [complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A s] with q hq
  rw [hq]; exact hs q

/-! ### The chart-disc comparison -/

local notation "Fr[" p "]" => arakelovSmoothingFrame C σ hSmooth P p
local notation "δ[" i "]" => arakelovSmoothingDelta C σ hSmooth P i
local notation "Th[" i "]" => cthickening (arakelovSmoothingDelta C σ hSmooth P i)
  (arakelovSmoothingCore C σ hSmooth P i)

/-- The Lebesgue `L¹` norm on a chart disc inside the thickening is at most `m_i⁻¹ ‖t‖_{L¹(μ)}`. -/
theorem arakelovC0_chart_integral_le (i : P.frames)
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) (a : ℂ) (r : ℝ)
    (hS : closedBall a r ⊆ Th[i]) :
    (∫ z in ball a r, ‖t.val ((Φ i).symm z)‖) ≤
      (arakelovSmoothingLower C σ hSmooth P A i)⁻¹ * ∫ p, ‖t.val p‖ ∂μA := by
  have hm := arakelovSmoothingLower_pos C σ hSmooth P A i
  have hSt : closedBall a r ⊆ (Φ i).target := hS.trans (arakelovSmoothingDelta_subset C σ hSmooth P i)
  have htc := complexFibreSmoothScalar_continuous C σ hSmooth t
  let F : ℂ → ℂ := fun z => t.val ((Φ i).symm z)
  have hFc : ContinuousOn F (Φ i).target := htc.comp_continuousOn (Φ i).continuousOn_symm
  have hFn : ContinuousOn (fun z => ‖F z‖) (closedBall a r) := (hFc.mono hSt).norm
  let g : ℂ → ℂ := (ball a r).indicator fun z => ((‖F z‖ : ℝ) : ℂ)
  have hgm : Measurable g := by
    have h := ContinuousOn.measurable_piecewise
      ((Complex.continuous_ofReal.comp_continuousOn hFn).mono ball_subset_closedBall)
      (continuousOn_const (c := (0 : ℂ))) (isOpen_ball (x := a) (ε := r)).measurableSet
    convert h using 1
  have hgi : Integrable g := by
    have h1 : IntegrableOn (fun z => ((‖F z‖ : ℝ) : ℂ)) (closedBall a r) :=
      (Complex.continuous_ofReal.comp_continuousOn hFn).integrableOn_compact
        (isCompact_closedBall a r)
    exact (integrable_indicator_iff measurableSet_ball).mpr (h1.mono_set ball_subset_closedBall)
  have hgz : ∀ z, z ∉ closedBall a r → g z = 0 := fun z hz =>
    Set.indicator_of_notMem (fun h => hz (ball_subset_closedBall h)) _
  have hint := complexFibreBorelChartExtension_integrable C σ hSmooth O P A i.val g hgm hgi
    (closedBall a r) (isCompact_closedBall a r) hSt hgz
  have hval := complexFibreBorelChartExtension_integral C σ hSmooth O P A i.val g hgm hgi
    (closedBall a r) (isCompact_closedBall a r) hSt hgz
  -- the right-hand side is the real integral of `A ‖F‖` over the disc
  have hrhs : (fun z => (A.weight i.val z : ℂ) * g z) =
      fun z => (((ball a r).indicator (fun z => A.weight i.val z * ‖F z‖) z : ℝ) : ℂ) := by
    funext z
    simp only [g]
    by_cases hz : z ∈ ball a r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; push_cast; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero, Complex.ofReal_zero]
  rw [hrhs, integral_complex_ofReal, integral_indicator measurableSet_ball] at hval
  -- lower bound by `m`
  have hAc : ContinuousOn (fun z => A.weight i.val z * ‖F z‖) (closedBall a r) :=
    ((A.smooth i.val).continuousOn.mono hSt).mul hFn
  have hI1 : IntegrableOn (fun z => ‖F z‖) (ball a r) :=
    (hFn.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hI2 : IntegrableOn (fun z => A.weight i.val z * ‖F z‖) (ball a r) :=
    (hAc.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hlow : arakelovSmoothingLower C σ hSmooth P A i * (∫ z in ball a r, ‖F z‖) ≤
      ∫ z in ball a r, A.weight i.val z * ‖F z‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI1.const_mul _) hI2 measurableSet_ball fun z hz => ?_
    exact mul_le_mul_of_nonneg_right
      (arakelovSmoothingLower_le C σ hSmooth P A i z (hS (ball_subset_closedBall hz)))
      (norm_nonneg _)
  -- upper bound by `∫ ‖t‖ dμ`
  have hup : (∫ p, complexFibreBorelChartExtension C σ hSmooth O i.val g p ∂μA).re ≤
      ∫ p, ‖t.val p‖ ∂μA := by
    have hre : (∫ p, complexFibreBorelChartExtension C σ hSmooth O i.val g p ∂μA).re =
        ∫ p, (complexFibreBorelChartExtension C σ hSmooth O i.val g p).re ∂μA :=
      (integral_re hint).symm
    rw [hre]
    refine integral_mono hint.re
      (complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _ htc).norm fun p => ?_
    by_cases hp : p ∈ (Φ i).source
    · rw [complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hp]
      simp only [g, F]
      by_cases hz : (Φ i) p ∈ ball a r
      · rw [Set.indicator_of_mem hz, Complex.ofReal_re, (Φ i).left_inv hp]
      · rw [Set.indicator_of_notMem hz, Complex.zero_re]; exact norm_nonneg _
    · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hp, Complex.zero_re]
      exact norm_nonneg _
  rw [hval, Complex.ofReal_re] at hup
  rw [le_inv_mul_iff₀ hm]
  exact hlow.trans hup

/-- The chart Laplacian of a smooth scalar is `-2πA` times the chart value of `Δ_F t`. -/
theorem arakelovC0_chart_laplacian_norm_le (i : P.frames)
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) (B : ℝ)
    (hB : ∀ q, ‖(LF t).val q‖ ≤ B) (z : ℂ) (hz : z ∈ (Φ i).target) :
    ‖localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth t.val i.val.center) z‖ ≤
      2 * Real.pi * A.weight i.val z * B := by
  have h := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A t i.val z hz
  have hA := A.positive i.val z hz
  have hc : (2 * (Real.pi : ℂ) * (A.weight i.val z : ℂ)) ≠ 0 := by
    have : (2 * Real.pi * A.weight i.val z : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have heq : localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth t.val i.val.center) z =
      -(((2 * Real.pi * A.weight i.val z : ℝ)) : ℂ) *
        complexFibreScalarInChart C σ hSmooth (LF t).val i.val.center z := by
    have hA' : (A.weight i.val z : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    rw [h]; push_cast; field_simp
  rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

/-- **MJR (1): the uniform `C⁰` estimate** `ArakelovScalarC0Estimate`, on a preconnected
`X_σ`, for every smooth area density. -/
theorem arakelovScalarC0Estimate_of_connected (hConnected : PreconnectedSpace Pt) :
    ArakelovScalarC0Estimate C σ hSmooth P A := by
  obtain ⟨γ, hγ, hgap⟩ := arakelovFaltingsSpectralGap C σ hSmooth P A
  obtain ⟨K₂, hK₂, hL1⟩ := arakelovSmoothScalar_L1_le_L2 C σ hSmooth P A
  obtain ⟨K₁, hK₁, hL2⟩ := arakelovSmoothScalar_L2_le_sup C σ hSmooth P A
  have hup : ∀ i : P.frames, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Th[i], A.weight i.val z ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := ((arakelovSmoothingCore_isCompact C σ hSmooth P i).cthickening
      (r := δ[i])).exists_bound_of_continuousOn
      ((A.smooth i.val).continuousOn.mono (arakelovSmoothingDelta_subset C σ hSmooth P i))
    refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left _ _))
  choose Amax hAmax0 hAmax using hup
  set Λ : ℝ := K₂ * (γ⁻¹ * K₁) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  let Kc : P.frames → ℝ := fun i =>
    2 * (4 / (Real.pi * (δ[i] / 2) ^ 2) *
      ((arakelovSmoothingLower C σ hSmooth P A i)⁻¹ * Λ) +
        2 * Real.pi * Amax i * (δ[i] / 2) ^ 2 / 8)
  have hKc0 : ∀ i, 0 ≤ Kc i := fun i => by
    have := arakelovSmoothingDelta_pos C σ hSmooth P i
    have := arakelovSmoothingLower_pos C σ hSmooth P A i
    have := hAmax0 i
    positivity
  refine ⟨∑ i, Kc i, fun t B hmean hB q => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB q)
  -- the global `L¹` bound
  have hL1t : (∫ p, ‖t.val p‖ ∂μA) ≤ Λ * B := by
    calc (∫ p, ‖t.val p‖ ∂μA) ≤ K₂ * ‖J t‖ := hL1 t
      _ ≤ K₂ * (γ⁻¹ * ‖J (LF t)‖) := mul_le_mul_of_nonneg_left
          (arakelovSmoothScalar_L2_le C σ hSmooth P A hConnected hγ hgap t hmean) hK₂
      _ ≤ K₂ * (γ⁻¹ * (K₁ * B)) := by
          gcongr; exact hL2 (LF t) B hB0 hB
      _ = Λ * B := by rw [hΛ]; ring
  -- the chart disc at `q`
  set i := Fr[q]
  set a := (Φ i) q
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P i
  have hqs : q ∈ (Φ i).source := P.support i (arakelovSmoothingFrame_mem C σ hSmooth P q)
  have hTh : closedBall a δ[i] ⊆ Th[i] :=
    arakelovSmoothing_closedBall_subset C σ hSmooth P q le_rfl
  have hsub : closedBall a δ[i] ⊆ (Φ i).target :=
    hTh.trans (arakelovSmoothingDelta_subset C σ hSmooth P i)
  set f := complexFibreScalarInChart C σ hSmooth t.val i.val.center
  have hf : ∀ z ∈ (Φ i).target, ContDiffAt ℝ 2 f z := fun z hz =>
    (complexFibreScalarInChart_contDiffAt C σ hSmooth t.val i.val.center z t.property hz.1).of_le
      (by decide)
  have hM : ∀ z ∈ closedBall a δ[i], ‖localEuclideanLaplacian f z‖ ≤
      2 * Real.pi * Amax i * B := by
    intro z hz
    refine (arakelovC0_chart_laplacian_norm_le C σ hSmooth P A i t B hB z (hsub hz)).trans ?_
    have := hAmax i z (hTh hz)
    gcongr
  have hdisc := arakelovC0_chart_integral_le C σ hSmooth P A i t a (δ[i] / 2)
    ((closedBall_subset_closedBall (by linarith)).trans hTh)
  have hint : IntegrableOn (fun z => ‖f z‖) (ball a (δ[i] / 2)) := by
    have hc : ContinuousOn (fun z => ‖f z‖) (closedBall a (δ[i] / 2)) := fun z hz =>
      (hf z (hsub (closedBall_subset_closedBall (by linarith) hz))).continuousAt.norm.continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hloc := arakelovC0_chart_local hf hδ hsub hM hint
  have hfa : f a = t.val q := by
    change t.val ((Φ i).symm ((Φ i) q)) = t.val q
    rw [(Φ i).left_inv hqs]
  rw [hfa] at hloc
  have hm := arakelovSmoothingLower_pos C σ hSmooth P A i
  have hdisc' : (∫ z in ball a (δ[i] / 2), ‖f z‖) ≤
      (arakelovSmoothingLower C σ hSmooth P A i)⁻¹ * (Λ * B) :=
    hdisc.trans (mul_le_mul_of_nonneg_left hL1t (inv_pos.mpr hm).le)
  have hq : ‖t.val q‖ ≤ Kc i * B := by
    refine hloc.trans ?_
    have h4 : 0 ≤ 4 / (Real.pi * (δ[i] / 2) ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hdisc' h4
    simp only [Kc]
    nlinarith
  exact hq.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hKc0 j) (Finset.mem_univ i)) hB0)

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
