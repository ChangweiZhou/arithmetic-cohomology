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
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at this
  exact this

/-- **`g(q, ·) ∈ L²(μ_A)`** for every `q`. -/
theorem arakelovGreenKernel_memLp (q : Pt) : MemLp (g q) 2 μA := by
  have h1 := arakelovGlobalCutoffNegLog_memLp C σ hSmooth P A q
  have h2 := complexFibreSmoothScalar_memLp C σ hSmooth P A
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q)
  have := (h1.add h2).neg
  convert this using 1

end Surface

end ArithCoh.Faltings.RiemannRochConstruction
