module

public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantAreaScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedH0LineMetricScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedH1LineMetricScaling
public import RequestProject.FiniteHermitian.DeterminantTwoHomotheties

/-! Canonical constant line-metric transport of the actual determinant line.

The original H0 and H1 class identities induce the genuine top-exterior /
inverse-dual tensor map. Their proved sqrt d homotheties give the exact ratio
(sqrt d)^h0 / (sqrt d)^h1. The degree equalities are retained explicitly via
the accepted degree adapter. No spectral invariance or determinant metric
compatibility is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean

private theorem lineMetricDetLineMapOfDegrees_norm
    {n m n' m' : ℕ} {V0 V1 W0 W1 : Type*}
    [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
    [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
    [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
    [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]
    (hn : n = n') (hm : m = m')
    (b0 : OrthonormalBasis (Fin n) ℂ V0) (b1 : OrthonormalBasis (Fin m) ℂ V1)
    (c0 : OrthonormalBasis (Fin n') ℂ W0) (c1 : OrthonormalBasis (Fin m') ℂ W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (u0 : V0 ≃ₗᵢ[ℂ] W0) (u1 : V1 ≃ₗᵢ[ℂ] W1)
    (a b : ℂ) (hb : b ≠ 0)
    (h0 : ∀ x, e0 x = a • u0 x) (h1 : ∀ x, e1 x = b • u1 x)
    (t : DetLine n m V0 V1) :
    detLineNorm c0 c1 (areaDetLineMapOfDegrees hn hm e0 e1 t) =
      (‖a‖ ^ n / ‖b‖ ^ m) * detLineNorm b0 b1 t := by
  subst n'
  subst m'
  simpa only [areaDetLineMapOfDegrees, areaDetLineDegreeEquiv,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply] using
    (detLineNorm_detLineMap_twoHomotheties b0 b1 c0 c1 e0 e1 u0 u1 a b hb h0 h1 t)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantLineMetricScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "DetHd" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A Hd
local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "n1" => Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)
local notation "N0" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "Nd" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A Hd

theorem integratedLineMetricH0_finrank_eq :
    n0 = Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A Hd) :=
  (complexFibreIntegratedH0LineMetricScaleEquiv C σ hSmooth L P A H d hd).finrank_eq

theorem integratedLineMetricH1_finrank_eq :
    n1 = Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A Hd) :=
  (complexFibreIntegratedH1LineMetricScaleEquiv C σ hSmooth L P A H d hd).finrank_eq

/-- The actual exterior/dual determinant map induced by the two original
class identities, with explicit proved degree identifications. -/
def complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv : DetH ≃ₗ[ℂ] DetHd :=
  areaDetLineMapOfDegrees
    (integratedLineMetricH0_finrank_eq C σ hSmooth L P A H d hd)
    (integratedLineMetricH1_finrank_eq C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH0LineMetricScaleEquiv C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH1LineMetricScaleEquiv C σ hSmooth L P A H d hd)

local notation "e" => complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
  C σ hSmooth L P A H d hd

/-- Both actual cohomology homotheties contribute, with the degree-one factor
inverted by the genuine dual exterior map. -/
theorem complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_norm (t : DetH) :
    Nd (e t) = ((Real.sqrt d) ^ n0 / (Real.sqrt d) ^ n1) * N0 t := by
  have h := lineMetricDetLineMapOfDegrees_norm
    (integratedLineMetricH0_finrank_eq C σ hSmooth L P A H d hd)
    (integratedLineMetricH1_finrank_eq C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A H)
    (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H)
    (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A Hd)
    (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A Hd)
    (complexFibreIntegratedH0LineMetricScaleEquiv C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH1LineMetricScaleEquiv C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH0LineMetricScaleUnitary C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH1LineMetricScaleUnitary C σ hSmooth L P A H d hd)
    (Real.sqrt d : ℂ) (Real.sqrt d : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne')
    (complexFibreIntegratedH0LineMetricScaleEquiv_eq_sqrt_smul C σ hSmooth L P A H d hd)
    (complexFibreIntegratedH1LineMetricScaleEquiv_eq_sqrt_smul C σ hSmooth L P A H d hd) t
  simpa only [complexFibreIntegratedCohomologyDeterminantNorm,
    complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d)] using h

/-- Generator-independent norm ratio, including either sign of the Euler
characteristic without natural-number subtraction. -/
theorem complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_norm_ratio
    {t : DetH} (ht : t ≠ 0) :
    Nd (e t) / N0 t = (Real.sqrt d) ^ n0 / (Real.sqrt d) ^ n1 := by
  have hn : N0 t ≠ 0 := fun hz => ht
    ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero C σ hSmooth L P A H t).mp hz)
  rw [complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_norm,
    mul_div_cancel_right₀ _ hn]

end ArithCoh.Archimedean
