module

public import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing
public import RequestProject.Archimedean.ComplexFibreComplementaryToHarmonic

/-!
# The literal metric-independent analytic Serre integral

For an original smooth L-valued (0,1)-form alpha and an ORIGINAL
complementary holomorphic section t, integrate alpha_i wedge (t_i dz_i)
with the existing finite chart partition. The density and the integral
contain no Hermitian coefficient metric and no chosen Riesz isomorphism.

Existing smooth inverse-metric forms prove integrability; the already
proved Stokes/orthogonality establishes vanishing on original Dolbeault
boundaries. The integrated perfect analytic Serre pairing is identified
with this very integral evaluated on its genuine harmonic representative.

This does NOT identify t with H0(omegaAdj tensor L^{-1}), establish GAGA,
or compare algebraic residue trace with the oriented integral.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance literalSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The original wedge density, with no Hermitian metric parameter. The
coefficient t is the ORIGINAL global complementary holomorphic section. -/
def complexFibreSupportedLiteralSerreDensity
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    orientedCoefficient
      (wedgeOne
        (form01 (complexFibreOriginalFormCoefficient C σ hSmooth L α i.val z))
        (form10 (t.val i.val z)))

/-- For ANY positive Hermitian coefficient metric, its actual inverse-form
construction has exactly the same wedge integrand as the metric-free one. -/
theorem complexFibreSupportedLiteralSerreDensity_eq_metric
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedLiteralSerreDensity C σ hSmooth L P α t i z =
      complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z := by
  rw [complexFibreSupportedLiteralSerreDensity,
    complexFibreSupportedMetricConjugateSerreDensity,
    complexFibreComplementaryInverseMetricForm_metricConjugate]

/-- Actual integrability: transport the prior geometric Hermitian integral
estimate through the proved inverse-form identity, not a new assumption. -/
theorem complexFibreSupportedLiteralSerreDensity_integrable
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : P.frames) :
    Integrable (complexFibreSupportedLiteralSerreDensity C σ hSmooth L P α t i) := by
  have he : complexFibreSupportedLiteralSerreDensity C σ hSmooth L P α t i =
      complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i :=
    funext (complexFibreSupportedLiteralSerreDensity_eq_metric C σ hSmooth L P H α t i)
  rw [he]
  exact complexFibreSupportedMetricConjugateSerreDensity_integrable
    C σ hSmooth L P H α _ i

/-- The finite oriented integral of the ORIGINAL form with the ORIGINAL
dual coefficient. The definition contains no coefficient metric or Riesz
choice; only the original finite smooth partition is retained. -/
def complexFibreLiteralSerreIntegral
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) : ℂ :=
  ∑ i : P.frames, ∫ z,
    complexFibreSupportedLiteralSerreDensity C σ hSmooth L P α t i z

/-- The same exact integral is obtained with EVERY auxiliary Hermitian
metric used to construct an inverse smooth form. -/
theorem complexFibreLiteralSerreIntegral_eq_metric
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreLiteralSerreIntegral C σ hSmooth L P α t =
      complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H α
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) := by
  unfold complexFibreLiteralSerreIntegral complexFibreSmoothMetricConjugateSerrePairing
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun z : ℂ => complexFibreSupportedLiteralSerreDensity
        C σ hSmooth L P α t i z) =
      (fun z : ℂ => complexFibreSupportedMetricConjugateSerreDensity
        C σ hSmooth L P H α
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z) :=
    funext (complexFibreSupportedLiteralSerreDensity_eq_metric C σ hSmooth L P H α t i)
  rw [he]

/-- Changing the auxiliary coefficient metric has no effect on the
actual oriented cup/wedge integral for fixed alpha and t. -/
theorem complexFibreSmoothMetricConjugateSerrePairing_inverseMetric_independent
    (H H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H α
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) =
    complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H' α
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H' t) :=
  (complexFibreLiteralSerreIntegral_eq_metric C σ hSmooth L P H α t).symm.trans
    (complexFibreLiteralSerreIntegral_eq_metric C σ hSmooth L P H' α t)

/-- The metric-free original integral kills every genuine smooth Dolbeault
boundary. The proof uses the previously established geometric Stokes
orthogonality, not a supplied trace-compatibility premise. -/
theorem complexFibreLiteralSerreIntegral_dbar
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreLiteralSerreIntegral C σ hSmooth L P
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) t = 0 := by
  rw [complexFibreLiteralSerreIntegral_eq_metric C σ hSmooth L P H]
  rw [complexFibreSmoothMetricConjugateSerrePairing_eq_inner]
  have hz :
      ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H
          (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t),
        complexFibreSmoothFormToL2 C σ hSmooth L P H
          (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mpr
      (complexFibreComplementaryInverseMetricForm_inner_dbar C σ hSmooth L P H t f)
  rw [hz, mul_zero]

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The actual, independently constructed PERFECT analytic Serre pairing
is the metric-free oriented integral on its real harmonic representative.
The coefficient t is not obtained by a chosen basis or trivialization. -/
theorem complexFibreIntegratedAnalyticSerrePairing_eq_literalSerreIntegral
    (u : ComplexFibreIntegratedH1 C σ hSmooth L P A H)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      complexFibreLiteralSerreIntegral C σ hSmooth L P
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H u)) t := by
  rw [complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral]
  unfold complexFibreHarmonicSerrePairing complexFibreSmoothMetricConjugateSerrePairing
    complexFibreLiteralSerreIntegral
  apply Finset.sum_congr rfl
  intro i _
  have hright := complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_rightInverse
    C σ hSmooth L P A H t
  have hcoef (z : ℂ) :
      complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t))
        i.val z = t.val i.val z := by
    have he := congrArg (fun s : ComplexFibreComplementaryHolomorphicSections
      C σ hSmooth L => s.val i.val z) hright
    change complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
        (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t))
      i.val z = t.val i.val z at he
    exact he
  have he :
      (fun z : ℂ => complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L
        P H (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H u))
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t)) i z) =
      (fun z : ℂ => complexFibreSupportedLiteralSerreDensity C σ hSmooth L P
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
          (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H u)) t i z) := by
    funext z
    simp only [complexFibreSupportedMetricConjugateSerreDensity,
      complexFibreSupportedLiteralSerreDensity, hcoef z]
  rw [he]

end ArithCoh.Archimedean
