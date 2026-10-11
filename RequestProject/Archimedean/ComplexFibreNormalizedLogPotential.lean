module

public import RequestProject.Archimedean.ComplexFibreGlobalCutoffNegLog
public import RequestProject.Archimedean.ComplexFibreCanonicalLogSmoothCorrection
public import RequestProject.Archimedean.ChartCutoffLogReality

/-!
# A constructed real integrable normalized logarithmic potential

The real smooth correction is chosen from the proved actual normalized
inverse construction. The potential is the literal cutoff negative logarithm
plus that correction, minus the cutoff potential's actual mean. This source
asserts no global distributional pairing. Its original analytic closure retains
publication holds on GlobalChartTestDecomposition, FormL2SmoothReconstruction,
LineOneFromFrame, and FormL2OverlapCompatibility (all ComplexFibre modules).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance normalizedLogPotentialPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance normalizedLogPotentialPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance normalizedLogPotentialPointBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- The actual global cutoff potential is real, including outside its chart. -/
theorem complexFibreGlobalCutoffNegLog_star (q p : ComplexRationalPoint C σ) :
    star (complexFibreGlobalCutoffNegLog C σ hSmooth q p) =
      complexFibreGlobalCutoffNegLog C σ hSmooth q p := by
  by_cases hp : p ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)).source
  · rw [complexFibreGlobalCutoffNegLog_apply C σ hSmooth q p hp]
    exact chartCutoffNegLogPotential_star _ _ _ _
  · rw [complexFibreGlobalCutoffNegLog_eq_zero C σ hSmooth q p hp, star_zero]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ

/-- The literal cutoff potential's mean for the given actual area measure. -/
def complexFibreCutoffNegLogMean (q : ComplexRationalPoint C σ) : ℂ :=
  (∫ p, complexFibreGlobalCutoffNegLog C σ hSmooth q p ∂μ) / (V : ℂ)

theorem complexFibreCutoffNegLogMean_star (q : ComplexRationalPoint C σ) :
    star (complexFibreCutoffNegLogMean C σ hSmooth P A q) =
      complexFibreCutoffNegLogMean C σ hSmooth P A q := by
  have hi : star (∫ p, complexFibreGlobalCutoffNegLog C σ hSmooth q p ∂μ) =
      ∫ p, complexFibreGlobalCutoffNegLog C σ hSmooth q p ∂μ := by
    calc
      _ = ∫ p, star (complexFibreGlobalCutoffNegLog C σ hSmooth q p) ∂μ :=
        (integral_conj).symm
      _ = _ := integral_congr_ae (Eventually.of_forall
        (complexFibreGlobalCutoffNegLog_star C σ hSmooth q))
  rw [complexFibreCutoffNegLogMean, star_div₀, hi, Complex.star_def, Complex.conj_ofReal]

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

/-- Choose the original real smooth correction from its actual proved existence. -/
def complexFibreChosenLogSmoothCorrection : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  Classical.choose
    (complexFibreCanonicalLog_exists_real_smooth_correction C σ hSmooth P A hConnected q)

theorem complexFibreChosenLogSmoothCorrection_im (p : ComplexRationalPoint C σ) :
    ((complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p).im = 0 :=
  (Classical.choose_spec
    (complexFibreCanonicalLog_exists_real_smooth_correction C σ hSmooth P A hConnected q)).1 p

/-- The chosen correction retains the actual pointwise Faltings-normalized action. -/
theorem complexFibreChosenLogSmoothCorrection_laplacian :
    complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q) =
        complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q :=
  (Classical.choose_spec
    (complexFibreCanonicalLog_exists_real_smooth_correction C σ hSmooth P A hConnected q)).2.1

theorem complexFibreChosenLogSmoothCorrection_integral :
    (∫ p, (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p ∂μ) = 0 :=
  (Classical.choose_spec
    (complexFibreCanonicalLog_exists_real_smooth_correction C σ hSmooth P A hConnected q)).2.2.2

/-- A genuine original globally smooth candidate for the regular part. -/
def complexFibreLogRegularPart : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q -
    complexFibreSmoothScalarConstant C σ hSmooth (complexFibreCutoffNegLogMean C σ hSmooth P A q)

theorem complexFibreLogRegularPart_apply (p : ComplexRationalPoint C σ) :
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p =
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p -
        complexFibreCutoffNegLogMean C σ hSmooth P A q := rfl

theorem complexFibreLogRegularPart_continuous :
    Continuous (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val :=
  complexFibreSmoothScalar_continuous C σ hSmooth _

theorem complexFibreLogRegularPart_star (p : ComplexRationalPoint C σ) :
    star ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p) =
      (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p := by
  have hv : star ((complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p) =
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p :=
    Complex.conj_eq_iff_im.mpr (complexFibreChosenLogSmoothCorrection_im C σ hSmooth P A hConnected q p)
  rw [complexFibreLogRegularPart_apply, star_sub, hv, complexFibreCutoffNegLogMean_star]

/-- The original corrected potential, with its normalization constant actually computed. -/
def complexFibreNormalizedLogPotential (p : ComplexRationalPoint C σ) : ℂ :=
  complexFibreGlobalCutoffNegLog C σ hSmooth q p +
    (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val p

theorem complexFibreNormalizedLogPotential_apply (p : ComplexRationalPoint C σ) :
    complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p =
      complexFibreGlobalCutoffNegLog C σ hSmooth q p +
        (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p -
          complexFibreCutoffNegLogMean C σ hSmooth P A q := by
  rw [complexFibreNormalizedLogPotential, complexFibreLogRegularPart_apply]
  ring

/-- Actual L1 follows from the genuine logarithmic integral and original smoothness. -/
theorem complexFibreNormalizedLogPotential_integrable :
    Integrable (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) μ :=
  (complexFibreGlobalCutoffNegLog_integrable C σ hSmooth P A q).add
    (complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreLogRegularPart_continuous C σ hSmooth P A hConnected q))

theorem complexFibreNormalizedLogPotential_star (p : ComplexRationalPoint C σ) :
    star (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p) =
      complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p := by
  rw [complexFibreNormalizedLogPotential, star_add, complexFibreGlobalCutoffNegLog_star,
    complexFibreLogRegularPart_star]

theorem complexFibreNormalizedLogPotential_im (p : ComplexRationalPoint C σ) :
    (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p).im = 0 :=
  Complex.conj_eq_iff_im.mp (complexFibreNormalizedLogPotential_star C σ hSmooth P A hConnected q p)

/-- Exact zero mean for the literal original potential. -/
theorem complexFibreNormalizedLogPotential_integral :
    (∫ p, complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q p ∂μ) = 0 := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  let v := complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q
  let c := complexFibreCutoffNegLogMean C σ hSmooth P A q
  have hp := complexFibreGlobalCutoffNegLog_integrable C σ hSmooth P A q
  have hv : Integrable v.val μ := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth v)
  have hsum : Integrable (fun p => complexFibreGlobalCutoffNegLog C σ hSmooth q p + v.val p) μ := by
    simpa only [Pi.add_apply] using hp.add hv
  have hV : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q)
  simp_rw [complexFibreNormalizedLogPotential_apply]
  rw [integral_sub hsum (integrable_const c), integral_add hp hv,
    complexFibreChosenLogSmoothCorrection_integral, add_zero, integral_const, Complex.real_smul]
  dsimp only [c, complexFibreCutoffNegLogMean]
  field_simp
  simp only [sub_self, mul_zero]

end ArithCoh.Archimedean
