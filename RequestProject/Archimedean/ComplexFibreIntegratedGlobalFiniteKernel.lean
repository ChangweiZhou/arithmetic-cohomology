module

public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalClosedRange
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite kernel of the actual integrated global differential

On a kernel, the exact Hilbert graph norm is the input norm. Compactness of the
input then makes the kernel unit ball compact, so Riesz's theorem applies.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

/-- Compact input and the exact graph norm imply a finite-dimensional kernel. -/
theorem finiteDimensional_ker_of_compact_graph_norm
    {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (hnorm : ∀ x, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖T x‖ ^ 2) :
    FiniteDimensional 𝕜 (LinearMap.ker T.toLinearMap) := by
  let N := LinearMap.ker T.toLinearMap
  letI : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  let JN : N →L[𝕜] G := J.comp N.subtypeL
  have hJN : IsCompactOperator JN := hJ.comp_clm N.subtypeL
  have hi : Isometry JN := AddMonoidHomClass.isometry_of_norm JN (by
    intro x
    have hx : T x.val = 0 := x.property
    have hs := hnorm x.val
    rw [hx, norm_zero] at hs
    change ‖J x.val‖ = ‖x.val‖
    nlinarith [norm_nonneg x.val, norm_nonneg (J x.val)])
  have hc := hi.isClosedEmbedding.isCompact_preimage
    (IsCompactOperator.isCompact_closure_image_closedBall (f := JN.toLinearMap) hJN 1)
  apply FiniteDimensional.of_isCompact_closedBall 𝕜 zero_lt_one (c := (0 : N))
  apply hc.of_isClosed_subset Metric.isClosed_closedBall
  intro x hx
  exact subset_closure ⟨x, hx, rfl⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedGlobalFiniteKernelPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The kernel of the actual completed global Dolbeault differential is finite dimensional. -/
theorem complexFibreIntegratedGlobalGraphDerivative_finiteDimensional_ker :
    FiniteDimensional ℂ
      (LinearMap.ker (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap) :=
  finiteDimensional_ker_of_compact_graph_norm
    (𝕜 := ℂ) (E := complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (F := ComplexFibreFormL2 C σ hSmooth L P H)
    (G := ComplexFibreLineL2 C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator C σ hSmooth L P A H)
    (complexFibreIntegratedGlobalGraph_norm_sq C σ hSmooth L P A H)

end ArithCoh.Archimedean
