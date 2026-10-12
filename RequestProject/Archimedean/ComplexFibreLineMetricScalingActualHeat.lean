module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingActualHeatEigen
public import RequestProject.Archimedean.HilbertBasisContinuousMapExt
public import RequestProject.Archimedean.ComplexFibreAreaScalingTransportedHeat

/-! Exact conjugacy of the two actual geometric heat operators at the same
time under constant line-metric scaling. The target heat uses its independently
constructed spectral basis. Equality is proved on the complete transported
basis using the preceding cross-basis spectral action theorem. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

/- Cache operator-level conversion at generic Hilbert spaces, avoiding kernel
reduction through the concrete geometric completion carriers. The underlying
pointwise diagonal conjugacy is an existing accepted theorem. -/
private theorem lineMetricHeat_diagonal_conjugacy_clm
    {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] F)
    (ev : ι → ℝ) (hev : ∀ i, 0 ≤ ev i) (t : ℝ≥0) :
    hilbertBasisDiagonalHeat (HilbertBasis.ofRepr (U.symm.trans b.repr)) ev hev t =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((hilbertBasisDiagonalHeat b ev hev t).comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro f
  exact hilbertBasisDiagonalHeat_conjugacy_of_unitary b U ev hev t f

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricActualHeatPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A Hd
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "BT" => complexFibreLineMetricScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H d hd
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "heat0" => complexFibreIntegratedHeatNNReal C σ hSmooth L P A H
local notation "heat1" => complexFibreIntegratedHeatNNReal C σ hSmooth L P A Hd

/-- The original target heat equals the diagonal multiplier on the separate
complete transported basis with the unchanged original eigenvalues. -/
theorem complexFibreIntegratedHeatNNReal_lineMetricScale_eq_transported (t : ℝ≥0) :
    heat1 t = hilbertBasisDiagonalHeat BT ev
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A H) t := by
  apply continuousLinearMap_eq_of_hilbertBasis BT
  intro i
  rw [complexFibreIntegratedHeatNNReal_lineMetricScale_transportBasis,
    hilbertBasisDiagonalHeat_apply_basis]

/-- Equality of actual bounded operators, with both original geometric heat
constructions retained and no basis-index identification. -/
theorem complexFibreIntegratedHeatNNReal_lineMetricScale_conjugacy (t : ℝ≥0) :
    heat1 t = (U).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((heat0 t).comp (U).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  exact (complexFibreIntegratedHeatNNReal_lineMetricScale_eq_transported
    C σ hSmooth L P A H d hd t).trans
      (lineMetricHeat_diagonal_conjugacy_clm B U ev
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
          C σ hSmooth L P A H) t)

/-- Same-time heat conjugacy on every vector of the actual target completion. -/
theorem complexFibreIntegratedHeatNNReal_lineMetricScale_conjugacy_apply
    (t : ℝ≥0) (f : E1) :
    heat1 t f = U (heat0 t ((U).symm f)) := by
  calc
    heat1 t f = hilbertBasisDiagonalHeat BT ev
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
          C σ hSmooth L P A H) t f :=
      congrArg (fun T : E1 →L[ℂ] E1 => T f)
        (complexFibreIntegratedHeatNNReal_lineMetricScale_eq_transported
          C σ hSmooth L P A H d hd t)
    _ = U (heat0 t ((U).symm f)) :=
      hilbertBasisDiagonalHeat_conjugacy_of_unitary B U ev
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
          C σ hSmooth L P A H) t f

end ArithCoh.Archimedean
