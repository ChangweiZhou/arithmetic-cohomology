module

public import RequestProject.Archimedean.ComplexFibreGlobalCutoffLogWeakIdentity
public import RequestProject.Archimedean.ComplexFibreLogRegularPart
public import RequestProject.Archimedean.ComplexFibreSmoothScalarBilinearGreen
public import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral

/-! The constructed original normalized logarithmic potential satisfies the
actual global weak positive Faltings equation. All integrability, smooth
correction, zero-mean compatibility, operator action and logarithmic regular-part
claims are proved by the imported concrete constructions. The four original
arithmetic publication holds and the accepted local Wentworth zero-integral
consumer remain explicit. The area is arbitrary positive smooth area; canonical
probability-area identification and symmetry of a two-point kernel are not claimed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance normalizedGreenPotentialTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance normalizedGreenPotentialMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance normalizedGreenPotentialBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- The exact positive Faltings scaling preserves the proved global
zero-integral conservation law of the actual original T*T Laplacian. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_integral_zero
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, (LF t).val p ∂μ) = 0 := by
  change (∫ p, (2 / (Real.pi : ℂ)) *
    (complexFibreSmoothScalarLaplacian C σ hSmooth A t).val p ∂μ) = 0
  rw [integral_const_mul, complexFibreSmoothScalarLaplacian_integral_zero C σ hSmooth P A t,
    mul_zero]

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

/-- The actual smooth correction transposes against every original smooth
test, with literal forcing rather than a supplied weak solution premise. -/
theorem complexFibreChosenLogSmoothCorrection_test_pairing
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p *
      (LF t).val p ∂μ) =
      ∫ p, (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p * t.val p ∂μ := by
  let v := complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q
  have hv : LF v = complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q :=
    complexFibreChosenLogSmoothCorrection_laplacian C σ hSmooth P A hConnected q
  have h := complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C σ hSmooth P A v t
    (complexFibreChosenLogSmoothCorrection_im C σ hSmooth P A hConnected q)
    (by intro p; rw [hv]; exact complexFibreCanonicalLogMeanZeroForcing_im C σ hSmooth P A q p)
  rw [hv] at h
  exact h

/-- Genuine normalized weak Green equation on the original geometric point
carrier. The singular potential is paired only with proved smooth tests;
its required product integrability is a conclusion, not an assumption. -/
theorem complexFibreNormalizedLogPotential_faltings_weak_identity
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p *
      (LF t).val p) μ ∧
    (∫ p, complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p * (LF t).val p ∂μ) =
      t.val q - ((V⁻¹ : ℝ) : ℂ) * (∫ p, t.val p ∂μ) := by
  let v := complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q
  let c := complexFibreCutoffNegLogMean C σ hSmooth P A q
  let h := complexFibreCanonicalLogAreaResidual C σ hSmooth A q
  let u := complexFibreGlobalCutoffNegLog C σ hSmooth q
  have hu := complexFibreGlobalCutoffNegLog_faltings_weak_identity C σ hSmooth P A q t
  have ht : Integrable t.val μ := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth t)
  have hL : Integrable (LF t).val μ := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth (LF t))
  have hv : Integrable (fun p => v.val p * (LF t).val p) μ :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      ((complexFibreSmoothScalar_continuous C σ hSmooth v).mul
        (complexFibreSmoothScalar_continuous C σ hSmooth (LF t)))
  have hc : Integrable (fun p => c * (LF t).val p) μ := hL.const_mul c
  have hs : Integrable (fun p => u p * (LF t).val p + v.val p * (LF t).val p) μ := by
    simpa only [Pi.add_apply] using hu.1.add hv
  have heq : (fun p => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p *
      (LF t).val p) =
      (fun p => (u p * (LF t).val p + v.val p * (LF t).val p) - c * (LF t).val p) := by
    funext p
    rw [complexFibreNormalizedLogPotential_apply]
    change (u p + v.val p - c) * (LF t).val p = _
    ring
  have hf : (∫ p, (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p * t.val p ∂μ) =
      -((V⁻¹ : ℝ) : ℂ) * (∫ p, t.val p ∂μ) - ∫ p, h.val p * t.val p ∂μ := by
    simp_rw [complexFibreCanonicalLogMeanZeroForcing_apply, sub_mul]
    rw [integral_sub (ht.const_mul _) hu.2.1, integral_const_mul]
  refine ⟨?_, ?_⟩
  · rw [heq]
    simpa only [Pi.sub_apply] using hs.sub hc
  · rw [heq, integral_sub hs hc, integral_add hu.1 hv, integral_const_mul,
      complexFibreSmoothScalarFaltingsLaplacian_integral_zero C σ hSmooth P A t,
      mul_zero, sub_zero, hu.2.2,
      complexFibreChosenLogSmoothCorrection_test_pairing C σ hSmooth P A hConnected q t, hf]
    ring

end ArithCoh.Archimedean
