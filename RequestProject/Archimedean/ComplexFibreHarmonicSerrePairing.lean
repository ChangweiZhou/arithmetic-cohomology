module

public import RequestProject.Archimedean.ChartForms
public import RequestProject.Archimedean.ComplexFibreHarmonicOneSmoothRepresentative

/-!
# The oriented integral against harmonic complementary coefficients

The original smooth (0,1)-form is wedged with the literal coefficient
`H * conj(omega)` in the complementary (1,0)-direction. Integration uses the
actual finite frame partition. The sign and factor are derived from the
coordinate wedge in the positive real frame `(1,i)`, and the resulting
integral is exactly `2i` times the existing integrated Hermitian pairing.

For an actual harmonic-one vector, its proved original smooth representative
provides the complementary coefficient. The adjoint-kernel orthogonality
then proves that this integral vanishes on every original smooth Dolbeault
boundary. No compatibility premise, arbitrary complementary-section
surjectivity, algebraic canonical-line comparison, or perfectness is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance harmonicSerrePairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The supported literal wedge density, with the original (0,1)-form first
and the metric-conjugate complementary coefficient second. -/
def complexFibreSupportedMetricConjugateSerreDensity
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    orientedCoefficient
      (wedgeOne
        (form01 (complexFibreOriginalFormCoefficient C σ hSmooth L α i.val z))
        (form10 (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H ω i.val z)))

/-- The factor `2i` comes from the actual wedge convention. -/
theorem complexFibreSupportedMetricConjugateSerreDensity_eq_pairingDensity
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α ω i z =
      (2 * Complex.I) *
        complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω α i z := by
  simp only [complexFibreSupportedMetricConjugateSerreDensity,
    complementary_wedge_coefficient, complexFibreMetricConjugateFormCoefficient,
    complexFibreSupportedFormPairingDensity]
  ring

/-- The literal wedge density is integrable, using the proved integrability
of the original smooth Hermitian form density. -/
theorem complexFibreSupportedMetricConjugateSerreDensity_integrable
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) :
    Integrable
      (complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α ω i) := by
  have he : complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α ω i =
      fun z => (2 * Complex.I) *
        complexFibreSupportedFormPairingDensity C σ hSmooth L P H ω α i z :=
    funext (complexFibreSupportedMetricConjugateSerreDensity_eq_pairingDensity
      C σ hSmooth L P H α ω i)
  rw [he]
  exact (complexFibreSupportedFormPairingDensity_integrable
    C σ hSmooth L P H ω α i).const_mul _

/-- Oriented integration of the original form against a literal
metric-conjugate complementary coefficient, over the actual partition. -/
def complexFibreSmoothMetricConjugateSerrePairing
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) : ℂ :=
  ∑ i : P.frames, ∫ z,
    complexFibreSupportedMetricConjugateSerreDensity C σ hSmooth L P H α ω i z

theorem complexFibreSmoothMetricConjugateSerrePairing_eq_formPairing
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H α ω =
      (2 * Complex.I) * complexFibreIntegratedFormPairing C σ hSmooth L P H ω α := by
  simp only [complexFibreSmoothMetricConjugateSerrePairing,
    complexFibreSupportedMetricConjugateSerreDensity_eq_pairingDensity,
    integral_const_mul, complexFibreIntegratedFormPairing, Finset.mul_sum]

/-- Identification with the actual Hermitian inner product, with its
conjugate-linear argument in exactly the required position. -/
theorem complexFibreSmoothMetricConjugateSerrePairing_eq_inner
    (α ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H α ω =
      (2 * Complex.I) *
        ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H ω,
          complexFibreSmoothFormToL2 C σ hSmooth L P H α⟫_ℂ := by
  rw [complexFibreSmoothFormToL2_inner,
    complexFibreSmoothMetricConjugateSerrePairing_eq_formPairing]


/-- The oriented integral against the complementary coefficient constructed
from the original smooth representative of an actual harmonic-one vector. -/
def complexFibreHarmonicSerrePairing
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) : ℂ :=
  complexFibreSmoothMetricConjugateSerrePairing C σ hSmooth L P H α
    (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g)

/-- The actual oriented integral equals `2i` times the actual completed
Hermitian pairing; no supplied comparison identity is needed. -/
theorem complexFibreHarmonicSerrePairing_eq_inner
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    complexFibreHarmonicSerrePairing C σ hSmooth L P A H α g =
      (2 * Complex.I) *
        ⟪complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val,
          complexFibreSmoothFormToL2 C σ hSmooth L P H α⟫_ℂ := by
  rw [complexFibreHarmonicSerrePairing,
    complexFibreSmoothMetricConjugateSerrePairing_eq_inner,
    complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2]

/-- The original smooth differential belongs to the actual closed global
Dolbeault range, by its literal smooth graph inclusion. -/
theorem complexFibreSmoothFormToL2_dbar_mem_graphDerivative_range
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) ∈
      LinearMap.range
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap := by
  refine ⟨complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f), ?_⟩
  change complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H)
          ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f))) = _
  rw [LinearEquiv.apply_symm_apply]

/-- Adjoint-kernel orthogonality annihilates every original smooth boundary. -/
theorem complexFibreHarmonicSerrePairing_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    complexFibreHarmonicSerrePairing C σ hSmooth L P A H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) g = 0 := by
  rw [complexFibreHarmonicSerrePairing_eq_inner]
  have hz :
      ⟪complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g.val,
        complexFibreSmoothFormToL2 C σ hSmooth L P H
          (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (complexFibreSmoothFormToL2_dbar_mem_graphDerivative_range C σ hSmooth L P A H f)
      (complexFibreIntegratedHarmonicOne_input_mem_orthogonal C σ hSmooth L P A H g)
  rw [hz, mul_zero]

/-- Adding an original smooth Dolbeault boundary does not change the
literal oriented integral against the constructed harmonic coefficient. -/
theorem complexFibreHarmonicSerrePairing_add_dbar
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :
    complexFibreHarmonicSerrePairing C σ hSmooth L P A H
        (α + complexFibreOpenLineDbar C σ hSmooth L ⊤ f) g =
      complexFibreHarmonicSerrePairing C σ hSmooth L P A H α g := by
  have hadd : complexFibreHarmonicSerrePairing C σ hSmooth L P A H
        (α + complexFibreOpenLineDbar C σ hSmooth L ⊤ f) g =
      complexFibreHarmonicSerrePairing C σ hSmooth L P A H α g +
        complexFibreHarmonicSerrePairing C σ hSmooth L P A H
          (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) g := by
    simp only [complexFibreHarmonicSerrePairing_eq_inner, map_add, inner_add_right, mul_add]
  rw [hadd, complexFibreHarmonicSerrePairing_dbar, add_zero]

end ArithCoh.Archimedean
