module

public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOne
public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointCompact
public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalFiniteKernel

/-!
# Finite dimensionality of the genuine weak L² degree-one cokernel

Compactness of the actual adjoint graph input and its exact graph norm prove
finite dimensionality of its kernel. The previously proved literal harmonic
representative equivalences transfer this result to the range orthogonal and
the genuine weak L² quotient. All inputs are the original curve, finite frame
partition, area density, and line metric; there are no additional compactness,
regularity, or finite-dimensionality assumptions.

This file does not assert smooth regularity, a sheaf-H¹ comparison, or GAGA.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFiniteWeakH1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The kernel of the genuine unbounded adjoint, represented in its actual
Hilbert graph, is finite dimensional by the proved compact graph inclusion. -/
theorem complexFibreIntegratedHarmonicOne_finiteDimensional :
    FiniteDimensional ℂ (ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :=
  finiteDimensional_ker_of_compact_graph_norm
    (complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H)
    (complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H)
    (complexFibreIntegratedAdjointGraphInput_isCompactOperator C σ hSmooth L P A H)
    (complexFibreIntegratedAdjointGraph_norm_sq C σ hSmooth L P A H)

/-- The orthogonal complement of the actual global Dolbeault range is finite dimensional. -/
theorem complexFibreIntegratedDbarRange_orthogonal_finiteDimensional :
    FiniteDimensional ℂ
      (LinearMap.range
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap)ᗮ := by
  letI := complexFibreIntegratedHarmonicOne_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth L P A H).finiteDimensional

/-- The genuine weak L² degree-one cohomology quotient is finite dimensional. -/
theorem complexFibreIntegratedWeakL2H1_finiteDimensional :
    FiniteDimensional ℂ (ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H) := by
  letI := complexFibreIntegratedHarmonicOne_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H).symm.finiteDimensional

/-- Equivalently, the literal cokernel of the genuine unbounded Dolbeault
operator on its proved dense domain is finite dimensional. -/
theorem complexFibreIntegratedDbarOperator_finiteDimensional_cokernel :
    FiniteDimensional ℂ
      (ComplexFibreFormL2 C σ hSmooth L P H ⧸
        LinearMap.range (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).toFun) := by
  rw [complexFibreIntegratedDbarOperator_linear_range_eq]
  exact complexFibreIntegratedWeakL2H1_finiteDimensional C σ hSmooth L P A H

/-- Weak L² degree-one dimension is exactly the dimension of the genuine
adjoint-kernel harmonic representative space. -/
theorem complexFibreIntegratedWeakL2H1_finrank_eq_harmonicOne :
    Module.finrank ℂ (ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H) =
      Module.finrank ℂ (ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H) :=
  (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H).finrank_eq

end ArithCoh.Archimedean
