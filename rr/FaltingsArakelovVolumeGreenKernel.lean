import FaltingsArakelovVolumeSmoothing
import RequestProject.Archimedean.ComplexFibreScalarRealMeanZeroCorrection
import RequestProject.Archimedean.ComplexFibreScalarAreaL2Density
import RequestProject.Archimedean.ChartCauchyKernel

/-! # T2-b: the Green operator is the integral operator of `g`, on all of `L²` (M14 follow-up)

`arakelovScalarGreenOperator_kernel_L2`: for EVERY `f ∈ L²(μ_A)` (in particular every bounded
measurable `K_n(P, ·)`), the Green operator `𝒢 f` is a.e. the function
`q ↦ ∫ g(q,p) f(p) dμ_A(p)`, `g(q,p) = -u_q(p)` (= `log G_A(q,p)` for `p ≠ q`).
Consequently `⟪v_k, 𝒢 v_l⟫ = ∫∫ conj v_k(P) g(P,Q) v_l(Q)`, i.e. `g̃_n(P_k, P_l)` for real
kernels (`arakelovGreenSmoothing_inner_eq`).

Ingredients:
* `arakelovGreenKernel_memLp`: `g(q, ·) ∈ L²(μ_A)` for every `q` (local `log²` integrability);
* the identity on smooth `s` (solvability of `Δ_F t = s - mean`, HEAD
  `complexFibreScalarMeanZeroInverse_existsUnique` + smooth regularity, then the weak
  identity), and constants (`∫ u_q = 0`);
* density of smooth scalars in `L²` (HEAD), a.e. convergence of an `L²` subsequence, and
  pointwise convergence `⟪g(q,·), s_n⟫ → ⟪g(q,·), f⟫` for every `q`.
No joint measurability of `g` on `X × X` is used.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology InnerProductSpace
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### `log²` is locally integrable in the plane -/

theorem arakelovLog_sq_le (x : ℝ) (hx : 0 ≤ x) : Real.log x ^ 2 ≤ 4 * (x + 2 + x⁻¹) := by
  set y := Real.sqrt x with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg x
  have hyx : y ^ 2 = x := Real.sq_sqrt hx
  have hlog : Real.log x = 2 * Real.log y := by
    rw [hy, Real.log_sqrt hx]; ring
  have habs : |Real.log y| ≤ y + y⁻¹ := by
    apply abs_le.mpr
    constructor
    · linarith [Real.neg_inv_le_log hy0, hy0]
    · linarith [Real.log_le_self hy0, inv_nonneg.mpr hy0]
  have hsq : Real.log y ^ 2 ≤ (y + y⁻¹) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hexp : (y + y⁻¹) ^ 2 ≤ x + 2 + x⁻¹ := by
    rcases hy0.lt_or_eq with hpos | hzero
    · rw [← hyx]; field_simp; ring_nf; rfl
    · rw [← hzero] at hyx; rw [← hyx, ← hzero]; norm_num
  rw [hlog]; nlinarith

theorem arakelovLogSq_integrableOn_ball (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => 4 * (‖z - a‖ + 2 + ‖z - a‖⁻¹)) (ball a R) := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z - a‖) (ball a R) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall a R)).mono_set ball_subset_closedBall
  have h2 : IntegrableOn (fun _ : ℂ => (2 : ℝ)) (ball a R) :=
    integrableOn_const (measure_ball_lt_top).ne
  have h3 : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (ball a R) := by
    have h0 : Integrable ((ball (0 : ℂ) R).indicator fun x : ℂ => ‖x⁻¹‖) :=
      (integrable_indicator_iff measurableSet_ball).mpr (complexInv_integrableOn_ball R).norm
    rw [← integrable_indicator_iff measurableSet_ball]
    refine (h0.comp_sub_right a).congr (Eventually.of_forall fun z => ?_)
    simp only [Set.indicator, mem_ball, dist_eq_norm, norm_inv, sub_zero]
  exact ((h1.add h2).add h3).const_mul 4

/-- `‖-χ(z) log|z-a|‖²` is integrable for a test function `χ`. -/
theorem arakelovCutoffNegLog_sq_integrable (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    Integrable (fun z => ‖chartCutoffNegLogPotential Ω a ha z‖ ^ 2) := by
  let χ := chartLogCutoff Ω a ha
  obtain ⟨M, hM⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
  obtain ⟨R, hR⟩ := (χ.hasCompactSupport.isBounded).subset_closedBall a
  have hI := (integrable_indicator_iff measurableSet_ball).mpr
    ((arakelovLogSq_integrableOn_ball a (R + 1)).const_mul (M ^ 2))
  refine hI.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((chartCutoffNegLogPotential_measurable Ω a ha).norm.pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hval : ‖chartCutoffNegLogPotential Ω a ha z‖ = ‖χ z‖ * |Real.log ‖z - a‖| := by
      simp only [chartCutoffNegLogPotential, norm_neg, norm_mul, chartLogNormAt, chartLogNorm,
        Complex.norm_real, Real.norm_eq_abs]
      rfl
    by_cases hz : z ∈ tsupport (χ : ℂ → ℂ)
    · have hzb : z ∈ ball a (R + 1) := by
        have := hR hz; rw [mem_closedBall] at this; rw [mem_ball]; linarith
      rw [Set.indicator_of_mem hzb, hval, mul_pow, sq_abs]
      have hl := arakelovLog_sq_le ‖z - a‖ (norm_nonneg _)
      have hχ : ‖χ z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM z) 2
      have h4 : 0 ≤ 4 * (‖z - a‖ + 2 + ‖z - a‖⁻¹) := by positivity
      calc ‖χ z‖ ^ 2 * Real.log ‖z - a‖ ^ 2 ≤ M ^ 2 * (4 * (‖z - a‖ + 2 + ‖z - a‖⁻¹)) :=
            mul_le_mul hχ hl (sq_nonneg _) (sq_nonneg _)
        _ = _ := rfl
    · rw [chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)) _

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovGreenKernelPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovGreenKernelPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovGreenKernelPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A)
local notation "𝒢" => arakelovScalarGreenOperator C σ hSmooth P A
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "g" => arakelovGreenKernel C σ hSmooth P A hConnected

/-- The cutoff potential is square integrable. -/
theorem arakelovGlobalCutoffNegLog_memLp (q : Pt) :
    MemLp (complexFibreGlobalCutoffNegLog C σ hSmooth q) 2 μA := by
  let Ω := complexFibreCutoffLogChartTarget C σ hSmooth q
  let a := complexFibreCutoffLogChartPole C σ hSmooth q
  let ha : a ∈ Ω := complexFibreCutoffLogChartPole_mem C σ hSmooth q
  let c := chartCutoffNegLogPotential Ω a ha
  let j := complexFibreCanonicalUnitFrameChart C σ q
  let c2 : ℂ → ℂ := fun z => ((‖c z‖ ^ 2 : ℝ) : ℂ)
  have hc2m : Measurable c2 :=
    Complex.measurable_ofReal.comp ((chartCutoffNegLogPotential_measurable Ω a ha).norm.pow_const 2)
  have hc2i : Integrable c2 := (arakelovCutoffNegLog_sq_integrable Ω a ha).ofReal
  have hc2z : ∀ z, z ∉ tsupport (chartLogCutoff Ω a ha) → c2 z = 0 := by
    intro z hz
    simp only [c2, c, chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz, norm_zero]
    norm_num
  have hI := complexFibreBorelChartExtension_integrable C σ hSmooth O P A j c2 hc2m hc2i
    (tsupport (chartLogCutoff Ω a ha)) (chartLogCutoff Ω a ha).hasCompactSupport
    (chartLogCutoff Ω a ha).tsupport_subset hc2z
  have heq : complexFibreBorelChartExtension C σ hSmooth O j c2 =
      fun p => ((‖complexFibreGlobalCutoffNegLog C σ hSmooth q p‖ ^ 2 : ℝ) : ℂ) := by
    funext p
    by_cases hp : p ∈ (complexFibreLineFrameChart C σ hSmooth O j).source
    · rw [complexFibreBorelChartExtension_apply C σ hSmooth O j c2 hp,
        complexFibreGlobalCutoffNegLog_apply C σ hSmooth q p hp]
    · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth O j c2 hp,
        complexFibreGlobalCutoffNegLog_eq_zero C σ hSmooth q p hp, norm_zero]
      norm_num
  rw [heq] at hI
  refine (memLp_two_iff_integrable_sq_norm
    (complexFibreGlobalCutoffNegLog_measurable C σ hSmooth q).aestronglyMeasurable).mpr ?_
  have := hI.re
  simp only [← Complex.ofReal_pow] at this
  exact this

/-- **`g(q, ·) ∈ L²(μ_A)`** for every `q`. -/
theorem arakelovGreenKernel_memLp (q : Pt) : MemLp (g q) 2 μA := by
  have h1 := arakelovGlobalCutoffNegLog_memLp C σ hSmooth P A q
  have h2 := complexFibreSmoothScalar_memLp C σ hSmooth P A
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q)
  have := (h1.add h2).neg
  convert this using 1

local notation "Nperp" => complexFibreScalarPositiveKernelComplement C σ hSmooth P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

omit [NumberField K] in
theorem arakelovCLM_apply_of_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : F →L[ℂ] F) (x a b y : F) (hx : x = a + b) (ha : T a = y) (hb : T b = 0) : T x = y := by
  rw [hx, map_add, ha, hb, add_zero]

/-- `𝒢` vanishes on the kernel (the constants). -/
theorem arakelovScalarGreenOperator_kernel_zero (x : E)
    (hx : x ∈ complexFibreScalarPositiveKernel C σ hSmooth P A) : 𝒢 x = 0 := by
  haveI : CompleteSpace Nperp :=
    (show IsClosed ((complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ : Set E) from
      Submodule.isClosed_orthogonal _).completeSpace_coe
  have h0 : (Nperp).orthogonalProjection x = 0 :=
    Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
      (Submodule.le_orthogonal_orthogonal _ hx)
  rw [arakelovScalarGreenOperator_apply]
  convert smul_zero _
  convert congrArg Subtype.val (map_zero (complexFibreScalarReducedInverse C σ hSmooth P A))

/-- **Kernel identity on smooth functions**: `𝒢 (J s) = ∫ g(·,p) s(p) dμ_A(p)` a.e. -/
theorem arakelovScalarGreenOperator_smooth (s : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    𝒢 (J s) =ᵐ[μA] fun q => ∫ p, g q p * s.val p ∂μA := by
  rcases isEmpty_or_nonempty Pt with he | ⟨⟨q0⟩⟩
  · exact Filter.Eventually.of_forall fun q => isEmptyElim q
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  set V : ℝ := Measure.real μA univ with hVdef
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q0
  set c : ℂ := ((V⁻¹ : ℝ) : ℂ) * ∫ p, s.val p ∂μA with hcdef
  set s0 := s - complexFibreSmoothScalarConstant C σ hSmooth c with hs0
  have hNperp : Nperp = complexFibreScalarAreaMeanZero C σ hSmooth P A :=
    complexFibreScalarPositiveKernel_orthogonal_eq_meanZero C σ hSmooth P A hConnected
  have hint_s : Integrable s.val μA := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth s)
  have hs0mean : (∫ p, s0.val p ∂μA) = 0 := by
    change (∫ p, (s.val p - c) ∂μA) = 0
    rw [integral_sub hint_s (integrable_const c), integral_const, Complex.real_smul, hcdef]
    change (∫ p, s.val p ∂μA) - (V : ℂ) * (((V⁻¹ : ℝ) : ℂ) * ∫ p, s.val p ∂μA) = 0
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV, Complex.ofReal_one, one_mul,
      sub_self]
  have hJs0 : (∫ p, (J s0) p ∂μA) = 0 :=
    (integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A s0)).trans hs0mean
  obtain ⟨u, hu, -⟩ := complexFibreScalarMeanZeroInverse_existsUnique C σ hSmooth P A hConnected
    (J s0) hJs0
  obtain ⟨t, ht⟩ := complexFibreScalarPositiveDbar_graph_exists_smooth_input C σ hSmooth P A u s0
    hu.1
  have hgraph : (J t, J s0) ∈ (complexFibreScalarPositiveDbar C σ hSmooth P A).graph := by
    rw [ht]; exact hu.1
  have htmean : (∫ p, t.val p ∂μA) = 0 := by
    rw [← integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t), ht]
    exact hu.2
  have hLap : complexFibreSmoothScalarLaplacian C σ hSmooth A t = s0 :=
    complexFibreSmoothScalarLaplacian_eq_of_positiveGraph C σ hSmooth P A t s0 hgraph
  set k : ℂ := ((Real.pi / 2 : ℝ) : ℂ) with hk
  -- the operator side
  have hs0N : J s0 ∈ Nperp := by rw [hNperp, complexFibreScalarAreaMeanZero_mem]; exact hJs0
  have htN : k • J t ∈ Nperp := by
    refine Submodule.smul_mem _ _ ?_
    rw [hNperp, complexFibreScalarAreaMeanZero_mem, ht]; exact hu.2
  have hg2 : (k • J t, k • J s0) ∈ (complexFibreScalarPositiveDbar C σ hSmooth P A).graph :=
    Submodule.smul_mem _ k hgraph
  have hG0 : 𝒢 (J s0) = -(k • J t) :=
    arakelovScalarGreenOperator_of_graph C σ hSmooth P A (J s0) hs0N (k • J t) htN hg2
  have hconst : J (complexFibreSmoothScalarConstant C σ hSmooth c) ∈
      complexFibreScalarPositiveKernel C σ hSmooth P A := by
    rw [complexFibreScalarPositiveKernel_eq_constants C σ hSmooth P A hConnected]
    exact ⟨c, rfl⟩
  have hsplit : J s = J s0 + J (complexFibreSmoothScalarConstant C σ hSmooth c) := by
    rw [← map_add, hs0, sub_add_cancel]
  have hG : 𝒢 (J s) = -(k • J t) :=
    arakelovCLM_apply_of_split 𝒢 _ _ _ _ hsplit hG0
      (arakelovScalarGreenOperator_kernel_zero C σ hSmooth P A _ hconst)
  -- the integral side
  have hw := complexFibreNormalizedLogPotential_faltings_weak_identity C σ hSmooth P A hConnected
  have hpt : ∀ q, (∫ p, g q p * s.val p ∂μA) = -(k * t.val q) := by
    intro q
    have hsv : ∀ p, s.val p = k * (LF t).val p + c := by
      intro p
      have h1 : s0.val p = s.val p - c := rfl
      have h2 : (LF t).val p = (2 / (Real.pi : ℂ)) *
          (complexFibreSmoothScalarLaplacian C σ hSmooth A t).val p := rfl
      rw [h2, hLap, h1, hk]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
      ring
    have hi1 : Integrable (fun p => g q p * (LF t).val p) μA := by
      have := (hw q t).1.neg
      convert this using 1
      funext p
      simp [arakelovGreenKernel]
    have hi2 : Integrable (g q) μA :=
      (complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected q).neg
    have hfun : (fun p => g q p * s.val p) =
        fun p => k * (g q p * (LF t).val p) + c * g q p := by
      funext p; rw [hsv]; ring
    rw [hfun, integral_add (hi1.const_mul k) (hi2.const_mul c), integral_const_mul,
      integral_const_mul, arakelovGreenKernel_convolution C σ hSmooth P A hConnected t q,
      htmean]
    have h0 : (∫ p, g q p ∂μA) = 0 := by
      simp only [arakelovGreenKernel]
      rw [integral_neg, complexFibreNormalizedLogPotential_integral, neg_zero]
    rw [h0]
    ring
  rw [hG]
  filter_upwards [Lp.coeFn_neg (k • J t), Lp.coeFn_smul k (J t),
    complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A t] with q h1 h2 h3
  rw [h1, Pi.neg_apply, h2, Pi.smul_apply, h3, hpt, smul_eq_mul]

/-- `∫ g(q,p) h(p) dμ_A(p) = ⟪g(q,·), h⟫_{L²}` (the kernel is real). -/
theorem arakelovGreenKernel_integral_eq_inner (q : Pt) (h : E) :
    (∫ p, g q p * h p ∂μA) = ⟪(arakelovGreenKernel_memLp C σ hSmooth P A hConnected q).toLp, h⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(arakelovGreenKernel_memLp C σ hSmooth P A hConnected q).coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply']
  congr 1
  simp only [arakelovGreenKernel, map_neg]
  congr 1
  exact (complexFibreNormalizedLogPotential_star C σ hSmooth P A hConnected q p).symm

/-- **T2-b kernel identification on `L²`.** For every `f ∈ L²(μ_A)` — in particular every
bounded measurable `K_n(P, ·)` — `𝒢 f = ∫ g(·, p) f(p) dμ_A(p)` almost everywhere. -/
theorem arakelovScalarGreenOperator_kernel_L2 (f : E) :
    𝒢 f =ᵐ[μA] fun q => ∫ p, g q p * f p ∂μA := by
  have hd := complexFibreSmoothScalarToAreaL2_denseRange C σ hSmooth P A
  obtain ⟨x, hxr, hxf⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose s hs using hxr
  have hG : Tendsto (fun n => 𝒢 (x n)) atTop (𝓝 (𝒢 f)) :=
    ((𝒢).continuous.tendsto f).comp hxf
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hsm : ∀ n, 𝒢 (x n) =ᵐ[μA] fun q => ∫ p, g q p * (x n) p ∂μA := by
    intro n
    rw [← hs n]
    filter_upwards [arakelovScalarGreenOperator_smooth C σ hSmooth P A hConnected (s n)] with q hq
    rw [hq]
    refine integral_congr_ae ?_
    filter_upwards [complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A (s n)] with p hp
    rw [hp]
  have hall := ae_all_iff.mpr hsm
  filter_upwards [hae, hall] with q hq1 hq2
  have hlim : Tendsto (fun i => (𝒢 (x (ns i))) q) atTop
      (𝓝 (⟪(arakelovGreenKernel_memLp C σ hSmooth P A hConnected q).toLp, f⟫_ℂ)) := by
    have hc : Tendsto (fun n => ⟪(arakelovGreenKernel_memLp C σ hSmooth P A hConnected q).toLp,
        x n⟫_ℂ) atTop (𝓝 ⟪(arakelovGreenKernel_memLp C σ hSmooth P A hConnected q).toLp, f⟫_ℂ) :=
      tendsto_const_nhds.inner hxf
    refine (hc.comp hns.tendsto_atTop).congr fun i => ?_
    simp only [Function.comp_apply]
    rw [hq2 (ns i), arakelovGreenKernel_integral_eq_inner]
  rw [arakelovGreenKernel_integral_eq_inner]
  exact tendsto_nhds_unique hq1 hlim

/-- Consequently `⟪v, 𝒢 w⟫ = ∫ conj v(q) ∫ g(q,p) w(p) dμ dμ`; for `v = K_n(P_k, ·)`,
`w = K_n(P_l, ·)` real this is `g̃_n(P_k, P_l) = (K_n * g * K_n)(P_k, P_l)`. -/
theorem arakelovGreenSmoothing_inner_eq (v w : E) :
    ⟪v, 𝒢 w⟫_ℂ = ∫ q, star (v q) * ∫ p, g q p * w p ∂μA ∂μA := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [arakelovScalarGreenOperator_kernel_L2 C σ hSmooth P A hConnected w] with q hq
  rw [hq, RCLike.inner_apply']
  rfl

end Surface

end ArithCoh.Faltings.RiemannRochConstruction
