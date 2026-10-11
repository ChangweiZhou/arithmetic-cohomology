module

public import RequestProject.Archimedean.ChartCutoffLogSmoothTest
public import RequestProject.Archimedean.ComplexFibreGlobalCutoffNegLog
public import RequestProject.Archimedean.ComplexFibreBorelChartIntegral
public import RequestProject.Archimedean.ComplexFibreCanonicalLogAreaResidual
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian

/-!
# Genuine global cutoff-potential weak Faltings identity

The literal original-point cutoff negative logarithm pairs against the actual
original smooth Faltings Laplacian. Its area-normalized Hessian-trace action,
the constructed compact local test, and actual Borel L1 chart integration give
the unit evaluation at the pole plus the actual original global smooth residual.
Both global products and the two local flat products have proved L1 witnesses.

The actual smooth-domain/action input retains the original chart-test
decomposition publication hold. The independent three form-reconstruction
holds used by the subsequent real correction also remain unchanged; this
weak-identity packet does not release or conceal any of the four gates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance globalCutoffLogWeakPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance globalCutoffLogWeakPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance globalCutoffLogWeakPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance globalCutoffLogWeakPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (q : ComplexRationalPoint C σ)

local notation "j" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O j
local notation "Ω" => complexFibreLineFrameTarget C σ hSmooth O j
local notation "a" => (φ) q
local notation "ha" => complexFibreCanonicalLogPole_mem_target C σ hSmooth q
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "R" => complexFibreCanonicalLogAreaResidual C σ hSmooth A q

/-- The already constructed original smooth residual is pointwise the Borel
extension of its actual compact chart test, including outside the chart. -/
theorem complexFibreCanonicalLogAreaResidual_eq_borelExtension :
    (R).val = complexFibreBorelChartExtension C σ hSmooth O j
      (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q) := by
  funext p
  by_cases hp : p ∈ (φ).source
  · rw [complexFibreBorelChartExtension_apply C σ hSmooth O j _ (p := p) hp]
    have h := complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q
      (complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q)
      ((φ) p) ((φ).map_source hp)
    rw [(φ).left_inv hp] at h
    exact h
  · have hR : (R).val p = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      hp (complexFibreCanonicalLogAreaResidual_tsupport_subset_source C σ hSmooth A q h))
    rw [hR, complexFibreBorelChartExtension_eq_zero C σ hSmooth O j _ hp]

/-- The actual global residual paired with an original smooth scalar has the
literal flat residual integral. Integrability is established independently of
any formal use of the integral identity. -/
theorem complexFibreCanonicalLogAreaResidual_smooth_test_pairing
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p => (R).val p * t.val p) μ ∧
      (∫ p, (R).val p * t.val p ∂μ) =
        (2 * (Real.pi : ℂ))⁻¹ *
          (∫ z : ℂ, chartCutoffLogResidual Ω a ha z * t.val ((φ).symm z)) := by
  let r := complexFibreCanonicalLogAreaResidualTest C σ hSmooth A q
  have hp := complexFibreBorelChartExtension_smooth_test_pairing C σ hSmooth O P A j
    (r : ℂ → ℂ) r.contDiff.continuous.measurable
    (r.contDiff.continuous.integrable_of_hasCompactSupport r.hasCompactSupport)
    (tsupport r) r.hasCompactSupport r.tsupport_subset
    (fun z hz => image_eq_zero_of_notMem_tsupport hz) t
  have hext : complexFibreBorelChartExtension C σ hSmooth O j (r : ℂ → ℂ) = (R).val :=
    (complexFibreCanonicalLogAreaResidual_eq_borelExtension C σ hSmooth A q).symm
  simp only [hext] at hp
  refine ⟨hp.1, hp.2.trans ?_⟩
  calc
    (∫ z : ℂ, (A.weight j z : ℂ) * r z * t.val ((φ).symm z)) =
        ∫ z : ℂ, (2 * (Real.pi : ℂ))⁻¹ *
          (chartCutoffLogResidual Ω a ha z * t.val ((φ).symm z)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        change (A.weight j z : ℂ) * r z * t.val ((φ).symm z) =
          (2 * (Real.pi : ℂ))⁻¹ *
            (chartCutoffLogResidual Ω a ha z * t.val ((φ).symm z))
        have hd : (A.weight j z : ℂ) * r z =
            (2 * (Real.pi : ℂ))⁻¹ * chartCutoffLogResidual Ω a ha z :=
          chartCutoffLogAreaResidualTest_density_mul Ω a ha (A.weight j) (A.smooth j) (A.positive j) z
        rw [hd, mul_assoc])
    _ = _ := integral_const_mul _ _

/-- The literal original global singular potential satisfies the genuine weak
Faltings equation against every original globally smooth scalar. The operator
on the left is the already constructed actual smooth-domain T*T action scaled
by 2/pi, with no extra domain or reality premise. -/
theorem complexFibreGlobalCutoffNegLog_faltings_weak_identity
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p => complexFibreGlobalCutoffNegLog C σ hSmooth q p *
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p) μ ∧
    Integrable (fun p => (R).val p * t.val p) μ ∧
    (∫ p, complexFibreGlobalCutoffNegLog C σ hSmooth q p *
      (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p ∂μ) =
      t.val q + ∫ p, (R).val p * t.val p ∂μ := by
  let f := complexFibreScalarInChart C σ hSmooth t.val q
  let χ := chartLogCutoff Ω a ha
  let g := chartCutoffNegLogPotential Ω a ha
  let u := complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t
  have hf : ContDiffOn ℝ ∞ f Ω := by
    intro z hz
    exact (complexFibreScalarInChart_contDiffAt C σ hSmooth t.val q z
      t.property hz.1).contDiffWithinAt
  have hflat := chartCutoffNegLogPotential_flat_smooth_identity Ω a ha f hf
  have hres := complexFibreCanonicalLogAreaResidual_smooth_test_pairing C σ hSmooth P A q t
  have hp := complexFibreBorelChartExtension_smooth_test_pairing C σ hSmooth O P A j g
    (chartCutoffNegLogPotential_measurable Ω a ha)
    (chartCutoffNegLogPotential_integrable Ω a ha)
    (tsupport χ) χ.hasCompactSupport χ.tsupport_subset
    (fun z hz => chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz) u
  have haction (z : ℂ) (hz : z ∈ (φ).target) :
      u.val ((φ).symm z) =
        -(2 * (Real.pi : ℂ) * (A.weight j z : ℂ))⁻¹ * localEuclideanLaplacian f z := by
    have h := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A t j z hz
    change u.val ((φ).symm z) =
      -(2 * (Real.pi : ℂ) * (A.weight j z : ℂ))⁻¹ * localEuclideanLaplacian f z at h
    exact h
  have hleft : (∫ z : ℂ, (A.weight j z : ℂ) * g z * u.val ((φ).symm z)) =
      ∫ z : ℂ, g z * (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian f z) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      change (A.weight j z : ℂ) * g z * u.val ((φ).symm z) =
        g z * (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian f z)
      by_cases hz : z ∈ tsupport χ
      · have hzΩ : z ∈ (φ).target := χ.tsupport_subset hz
        rw [haction z hzΩ]
        have hAz : (A.weight j z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.positive j z hzΩ).ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hAz, hpi] <;> ring
      · have hgzero : g z = 0 := chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz
        simp only [hgzero, mul_zero, zero_mul])
  have hfa : f a = t.val q := by
    change t.val ((φ).symm ((φ) q)) = t.val q
    have hq : q ∈ (φ).source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
    exact congrArg t.val ((φ).left_inv hq)
  refine ⟨hp.1, hres.1, ?_⟩
  calc
    _ = ∫ z : ℂ, (A.weight j z : ℂ) * g z * u.val ((φ).symm z) := hp.2
    _ = ∫ z : ℂ, g z * (-(2 * (Real.pi : ℂ))⁻¹ * localEuclideanLaplacian f z) := hleft
    _ = f a + (2 * (Real.pi : ℂ))⁻¹ *
        (∫ z : ℂ, chartCutoffLogResidual Ω a ha z * f z) := hflat.2.2
    _ = t.val q + ∫ p, (R).val p * t.val p ∂μ := by
      rw [hfa]
      exact congrArg (fun v : ℂ => t.val q + v) hres.2.symm

end ArithCoh.Archimedean
