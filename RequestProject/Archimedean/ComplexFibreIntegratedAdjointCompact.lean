module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointLocalization
public import RequestProject.Archimedean.ComplexFibreAdjointMetricRecovery
public import RequestProject.Archimedean.FiniteChartGraphRellich

/-!
# Compact inclusion of the genuine global Hilbert adjoint graph

The actual metric-weighted cutoff and its actual weak derivative, conjugated
as real continuous linear maps, belong to the proved local closed dbar graph.
Finite-chart Rellich compactness and bounded reciprocal metric multiplication
recover the original finite form coordinates. The closed finite-form carrier
and its proved equivalence with the integrated form completion then give
compactness of the genuine global adjoint graph inclusion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

/-- The real-linear conjugation argument is applied on an abstract complex
normed space. Its conclusion involves only the original complex-linear maps. -/
theorem isCompactOperator_finite_conjugate_chartGraph_inputs
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (u v : ι → E →L[ℂ] ChartL2) (S : ι → Set ℂ)
    (hS : ∀ i, IsCompact (S i))
    (hgraph : ∀ i x, (chartL2Conj (u i x), chartL2Conj (v i x)) ∈ chartDbarClosedGraph)
    (hsupp : ∀ i x, ∀ᵐ z ∂volume, z ∉ S i → u i x z = 0) :
    IsCompactOperator (ContinuousLinearMap.pi u) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E := RestrictScalars.isScalarTower ℝ ℂ E
  have hc := isCompactOperator_finite_chartGraph_inputs
    (fun i => chartL2Conj.comp ((u i).restrictScalars ℝ))
    (fun i => chartL2Conj.comp ((v i).restrictScalars ℝ)) S hS hgraph
    (fun i x => by
      filter_upwards [coeFn_chartL2Conj (u i x), hsupp i x] with z hc hs hz
      change chartL2Conj (u i x) z = 0
      rw [hc, hs hz, star_zero])
  let R : (ι → ChartL2) →L[ℝ] (ι → ChartL2) :=
    ContinuousLinearMap.pi (fun i => chartL2Conj.comp (ContinuousLinearMap.proj i))
  convert hc.clm_comp R using 1
  funext x i
  exact (chartL2Conj_involutive (u i x)).symm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedAdjointCompactPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Finite-chart Rellich compactness for the actual metric cutoffs of the
actual Mathlib adjoint graph; its exact local weak equation is already proved. -/
theorem complexFibreIntegratedAdjointMetricCutoff_isCompactOperator :
    IsCompactOperator (ContinuousLinearMap.pi (fun i : P.frames =>
      (complexFibreFormL2MetricCutoff C σ hSmooth L P H i).comp
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H))) := by
  letI : NormedSpace ℂ (complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) :=
    Submodule.normedSpace _
  exact isCompactOperator_finite_conjugate_chartGraph_inputs
    (E := complexFibreIntegratedAdjointGraph C σ hSmooth L P A H) (ι := P.frames)
    (fun i => (complexFibreFormL2MetricCutoff C σ hSmooth L P H i).comp
      (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H))
    (complexFibreIntegratedAdjointLocalDerivative C σ hSmooth L P A H)
    (complexFibrePartitionChartCompact C σ hSmooth L P)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P)
    (complexFibreIntegratedAdjointGraph_local_closedGraph C σ hSmooth L P A H)
    (fun i g => complexFibreFormL2MetricCutoff_support C σ hSmooth L P H i _)

/-- Every original finite form coordinate is recovered by bounded reciprocal
metric multiplication on the actual fixed chart compact. -/
theorem complexFibreIntegratedAdjointFiniteCoordinates_isCompactOperator :
    IsCompactOperator
      ((complexFibreFormL2FiniteCoordinates C σ hSmooth L P H).comp
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H)) := by
  let R : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
    ContinuousLinearMap.pi (fun i =>
      (complexFibreFormL2MetricRecovery C σ hSmooth L P H i).comp
        (ContinuousLinearMap.proj i))
  have hc := (complexFibreIntegratedAdjointMetricCutoff_isCompactOperator
    C σ hSmooth L P A H).clm_comp R
  convert hc using 1
  funext g i
  exact complexFibreFormL2CoordinateProjection_recover C σ hSmooth L P H i _

/-- The recovered coordinates take values in the actual closed finite-form
carrier, and remain compact there. -/
theorem complexFibreIntegratedAdjointFiniteCarrier_isCompactOperator :
    IsCompactOperator (fun g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H =>
      complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)) := by
  have hmem : ∀ g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H,
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H).comp
        (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) g ∈
        complexFibreFiniteFormL2Carrier C σ hSmooth L P := by
    intro g
    change complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
      (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g) ∈ _
    rw [← complexFibreIntegratedFiniteFormEquivalence_coordinates]
    exact Subtype.property _
  have hc := (complexFibreIntegratedAdjointFiniteCoordinates_isCompactOperator
    C σ hSmooth L P A H).codRestrict hmem
      (LinearMap.range (complexFibreFiniteFormL2Coordinates C σ hSmooth L P)).isClosed_topologicalClosure
  convert hc using 1
  funext g
  apply Subtype.ext
  exact complexFibreIntegratedFiniteFormEquivalence_coordinates C σ hSmooth L P H _

/-- Compactness of the genuine Hilbert adjoint graph inclusion, obtained from
the original geometry without any compactness or elliptic assumption. -/
theorem complexFibreIntegratedAdjointGraphInput_isCompactOperator :
    IsCompactOperator (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H) := by
  have hc := (complexFibreIntegratedAdjointFiniteCarrier_isCompactOperator
    C σ hSmooth L P A H).clm_comp
      (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).symm.toContinuousLinearMap
  convert hc using 1
  funext g
  exact ((complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).symm_apply_apply
    (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H g)).symm

end ArithCoh.Archimedean
