module

public import RequestProject.Archimedean.ComplexFibreCanonicalLogMeanZeroForcing
public import RequestProject.Archimedean.ComplexFibreScalarRealMeanZeroCorrection

/-! A genuine original smooth real correction for the logarithmic residual,
with Faltings's exact positive normalization. The normalized actual T*T inverse
is applied to (pi/2) times the constructed real mean-zero forcing. No regularity,
operator-domain, compatibility, or reality-preservation assumption is supplied.
The four existing arithmetic publication holds remain explicit. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance canonicalLogSmoothCorrectionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance canonicalLogSmoothCorrectionMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance canonicalLogSmoothCorrectionBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The constructed residual admits an original real smooth normalized
correction with exact positive Faltings action, retaining the genuine T*T graph. -/
theorem complexFibreCanonicalLog_exists_real_smooth_correction
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (q : ComplexRationalPoint C σ) :
    ∃ v : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (∀ p, (v.val p).im = 0) ∧
      complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A v =
        complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q ∧
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A v,
        complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
          (((Real.pi / 2 : ℝ) : ℂ) • complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q)) ∈
        (complexFibreScalarPositiveDbar C σ hSmooth P A).graph ∧
      (∫ p, v.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) P A) = 0 := by
  let f := complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q
  let g : complexFibreSmoothScalarSubmodule C σ hSmooth := ((Real.pi / 2 : ℝ) : ℂ) • f
  have hg (p : ComplexRationalPoint C σ) : (g.val p).im = 0 := by
    change ((((Real.pi / 2 : ℝ) : ℂ) * f.val p)).im = 0
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      complexFibreCanonicalLogMeanZeroForcing_im C σ hSmooth P A q p, mul_zero]
  have hg0 : (∫ p, g.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A) = 0 := by
    change (∫ p, ((Real.pi / 2 : ℝ) : ℂ) * f.val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) = 0
    rw [integral_const_mul, complexFibreCanonicalLogMeanZeroForcing_integral C σ hSmooth P A q,
      mul_zero]
  obtain ⟨v, hvreal, hv, hvgraph, hvmean⟩ :=
    complexFibreScalar_exists_real_smooth_meanZero_solution C σ hSmooth P A hConnected g hg hg0
  refine ⟨v, hvreal, ?_, hvgraph, hvmean⟩
  rw [complexFibreSmoothScalarFaltingsLaplacian, hv]
  change (2 / (Real.pi : ℂ)) • (((Real.pi / 2 : ℝ) : ℂ) • f) = f
  rw [smul_smul]
  have hc : (2 / (Real.pi : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [hc, one_smul]
end ArithCoh.Archimedean
