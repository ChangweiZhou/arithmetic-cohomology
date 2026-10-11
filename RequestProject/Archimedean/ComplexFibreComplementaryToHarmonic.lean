module

public import RequestProject.Archimedean.ComplexFibreComplementaryInverseMetric
public import RequestProject.Archimedean.ChartHolomorphicTestStokes
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestDecomposition
public import RequestProject.Archimedean.ComplexFibreGlobalChartTestFormPairing

/-!
# The genuine harmonic converse for complementary holomorphic sections

Compact-test Stokes and the actual finite chart-test decomposition imply
orthogonality of the inverse-metric form to every original smooth boundary.
Density of the original smooth graph extends this to the closed Dolbeault
range. The existing range-orthogonal equivalence then puts its completed
image into the actual adjoint kernel. Metric conjugation recovers the given
complementary section, so the constructed forward map is surjective.

No adjoint compatibility, representation, Stokes, or perfect-pairing premise
is supplied. Identification with the algebraic adjunction line is separate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace ComplexConjugate Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complementaryToHarmonicPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "B" => LinearMap.range (ContinuousLinearMap.toLinearMap
  (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H))

/-- Compact-test Stokes applies to the literal original inverse-metric form
and the genuine global chart-test differential. -/
theorem complexFibreComplementaryInverseMetricForm_inner_globalChartTest_dbar
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (f : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTest C σ hSmooth L i f)),
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t)⟫_ℂ = 0 := by
  rw [complexFibreSmoothFormToL2_inner,
    complexFibreIntegratedFormPairing_globalChartTest_dbar]
  have heq : (fun z => (H.weight i z : ℂ) * star (localDbar f z) *
      complexFibreOriginalFormCoefficient C σ hSmooth L
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z) =
      fun z => conj (localDbar f z * t.val i z) := by
    funext z
    have hc := congrArg conj
      (complexFibreComplementaryInverseMetricForm_metricConjugate C σ hSmooth L H t i z)
    change conj ((H.weight i z : ℂ) * conj
      (complexFibreOriginalFormCoefficient C σ hSmooth L
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z)) =
      conj (t.val i z) at hc
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at hc
    calc
      _ = conj (localDbar f z) * ((H.weight i z : ℂ) *
          complexFibreOriginalFormCoefficient C σ hSmooth L
            (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z) := by
        simp only [Complex.star_def]
        ring
      _ = conj (localDbar f z) * conj (t.val i z) := by rw [hc]
      _ = conj (localDbar f z * t.val i z) := (map_mul _ _ _).symm
  rw [heq, integral_conj,
    integral_localDbar_test_mul_analytic_eq_zero f (t.val i) (t.property.1 i), map_zero]

/-- The actual finite chart-test decomposition proves orthogonality to every
original smooth Dolbeault boundary. -/
theorem complexFibreComplementaryInverseMetricForm_inner_dbar
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f),
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t)⟫_ℂ = 0 := by
  classical
  rw [← complexFibreOpenLineDbar_globalChartTest_partition_sum C σ hSmooth L P f,
    map_sum, sum_inner]
  exact Finset.sum_eq_zero (fun i _ =>
    complexFibreComplementaryInverseMetricForm_inner_globalChartTest_dbar
      C σ hSmooth L P H t i.val (complexFibrePartitionCoefficientTest C σ hSmooth L P i f))

/-- Smooth graph density extends the proved identity to the genuine closed
Dolbeault graph, including both original domain and derivative data. -/
theorem complexFibreComplementaryInverseMetricForm_inner_graphDerivative
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) (g : G) :
    ⟪D g, complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t)⟫_ℂ = 0 := by
  let eta : F := complexFibreSmoothFormToL2 C σ hSmooth L P H
    (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t)
  have heq : (fun q : G => ⟪D q, eta⟫_ℂ) = fun _ : G => (0 : ℂ) := by
    apply (complexFibreIntegratedGlobalGraphOfSmooth_denseRange C σ hSmooth L P A H).equalizer
      ((D).continuous.inner continuous_const) continuous_const
    funext f
    change ⟪complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H) f)), eta⟫_ℂ = 0
    exact complexFibreComplementaryInverseMetricForm_inner_dbar C σ hSmooth L P H t _
  exact congrFun heq g

/-- The inverse-metric form belongs to the actual closed-range orthogonal. -/
theorem complexFibreComplementaryInverseMetricForm_mem_orthogonal
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) ∈ Bᗮ := by
  intro y hy
  obtain ⟨g, rfl⟩ := hy
  exact complexFibreComplementaryInverseMetricForm_inner_graphDerivative C σ hSmooth L P A H t g

/-- The actual harmonic graph vector is constructed from the inverse-metric
form, through the proved range-orthogonal identification. -/
def complexFibreComplementaryHolomorphicToHarmonicOne :
    ComplexFibreComplementaryHolomorphicSections C σ hSmooth L →ₗ⋆[ℂ]
      ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H := by
  let f := (complexFibreSmoothFormToL2 C σ hSmooth L P H).comp
    (complexFibreComplementaryInverseMetricFormMap C σ hSmooth L H)
  let q := f.codRestrict Bᗮ
    (complexFibreComplementaryInverseMetricForm_mem_orthogonal C σ hSmooth L P A H)
  exact (complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H).symm.toLinearMap.comp q

/-- The constructed harmonic vector has exactly the original inverse-metric
form as its completed input; its adjoint derivative is zero by construction. -/
theorem complexFibreComplementaryHolomorphicToHarmonicOne_input
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
        (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t).val =
      complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) := rfl

/-- Forward metric conjugation after the genuine harmonic converse recovers
every arbitrary actual complementary holomorphic section. -/
theorem complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_rightInverse
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H
      (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) = t := by
  have hs := complexFibreIntegratedHarmonicOne_smoothRepresentative_unique
    C σ hSmooth L P A H
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t)
    (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t)
    (complexFibreComplementaryHolomorphicToHarmonicOne_input C σ hSmooth L P A H t).symm
  apply Subtype.ext
  funext i z
  change complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
    (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
      (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t)) i z = t.val i z
  rw [← hs, complexFibreComplementaryInverseMetricForm_metricConjugate]

/-- Surjectivity is proved using actual Stokes, smooth reconstruction, and
the genuine adjoint kernel, with no supplied duality hypothesis. -/
theorem complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_surjective :
    Function.Surjective
      (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H) := by
  intro t
  exact ⟨complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t,
    complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_rightInverse C σ hSmooth L P A H t⟩

end ArithCoh.Archimedean
