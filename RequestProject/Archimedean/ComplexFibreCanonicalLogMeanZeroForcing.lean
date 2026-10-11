module

public import RequestProject.Archimedean.ComplexFibreCanonicalLogResidualReality
public import RequestProject.Archimedean.ComplexFibreCanonicalLogResidualIntegral
public import RequestProject.Archimedean.ComplexFibreGlobalAreaPositive
public import RequestProject.Archimedean.ComplexFibreScalarAreaMeanZero

/-!
# The actual real smooth zero-mean forcing for the logarithmic correction

For the given genuine area measure, set V to its literal total mass and h to
the constructed original smooth residual. The original smooth scalar
-1/V-h is real and has zero integral: positivity of V follows from the pole,
and integral h = -1 is the proved geometric chart integral identity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance canonicalLogMeanZeroForcingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance canonicalLogMeanZeroForcingPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance canonicalLogMeanZeroForcingPointBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (q : ComplexRationalPoint C σ)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "V" => Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ

/-- The forcing is in the unchanged original smooth scalar carrier. -/
def complexFibreCanonicalLogMeanZeroForcing : complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreSmoothScalarConstant C σ hSmooth (-((V⁻¹ : ℝ) : ℂ)) -
    complexFibreCanonicalLogAreaResidual C σ hSmooth A q

/-- Its point values are literally -1/V minus the constructed normalized residual. -/
theorem complexFibreCanonicalLogMeanZeroForcing_apply (p : ComplexRationalPoint C σ) :
    (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p =
      -((V⁻¹ : ℝ) : ℂ) - (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p := rfl

theorem complexFibreCanonicalLogMeanZeroForcing_star (p : ComplexRationalPoint C σ) :
    star ((complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p) =
      (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p := by
  simp only [complexFibreCanonicalLogMeanZeroForcing_apply, star_sub, star_neg,
    complexFibreCanonicalLogAreaResidual_star, Complex.star_def, Complex.conj_ofReal]

/-- The actual original smooth forcing is real-valued. -/
theorem complexFibreCanonicalLogMeanZeroForcing_im (p : ComplexRationalPoint C σ) :
    ((complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p).im = 0 :=
  Complex.conj_eq_iff_im.mp
    (complexFibreCanonicalLogMeanZeroForcing_star C σ hSmooth P A q p)

theorem complexFibreCanonicalLogMeanZeroForcing_integrable :
    Integrable (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val μ :=
  complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth _)

/-- Zero mean follows from proved positive area and proved residual compatibility. -/
theorem complexFibreCanonicalLogMeanZeroForcing_integral :
    (∫ p, (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p ∂μ) = 0 := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hc : Integrable (fun _ : ComplexRationalPoint C σ => -((V⁻¹ : ℝ) : ℂ)) μ :=
    integrable_const _
  have hh : Integrable (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val μ :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth _)
  have hV : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q)
  change (∫ p, -((V⁻¹ : ℝ) : ℂ) -
    (complexFibreCanonicalLogAreaResidual C σ hSmooth A q).val p ∂μ) = 0
  rw [integral_sub hc hh, integral_const,
    complexFibreCanonicalLogAreaResidual_integral C σ hSmooth P A q,
    Complex.real_smul, Complex.ofReal_inv, mul_neg, mul_inv_cancel₀ hV, sub_self]

/-- The genuine scalar L2 class has the same literal zero area integral. -/
theorem complexFibreCanonicalLogMeanZeroForcing_toAreaL2_integral :
    (∫ p, complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q) p ∂μ) = 0 := by
  calc
    _ = ∫ p, (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q).val p ∂μ :=
      integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A _)
    _ = 0 := complexFibreCanonicalLogMeanZeroForcing_integral C σ hSmooth P A q

/-- Exact input interface for the accepted actual mean-zero inverse. -/
theorem complexFibreCanonicalLogMeanZeroForcing_mem_meanZero :
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q) ∈
        complexFibreScalarAreaMeanZero C σ hSmooth P A :=
  (complexFibreScalarAreaMeanZero_mem C σ hSmooth P A _).mpr
    (complexFibreCanonicalLogMeanZeroForcing_toAreaL2_integral C σ hSmooth P A q)

/-- The constructed forcing in the literal integral-zero Hilbert subspace. -/
def complexFibreCanonicalLogMeanZeroForcingL2 : complexFibreScalarAreaMeanZero C σ hSmooth P A :=
  ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
      (complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q),
    complexFibreCanonicalLogMeanZeroForcing_mem_meanZero C σ hSmooth P A q⟩

end ArithCoh.Archimedean
