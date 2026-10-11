module

public import RequestProject.Archimedean.ComplexFibreIntegratedWeakAdjoint
public import RequestProject.Archimedean.LinearPMapUnitaryGraphComparison

/-!
# Small-carrier conjugation and the actual general line resolvent graph

Operator conjugation is constructed and its application, unit cancellation,
and compactness laws are proved before any geometric specialization. The
actual positive graph witness is likewise proved with arbitrary L, P, A, H.
This keeps concrete canonical-metric construction out of these reductions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

section Conjugation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The actual conjugated continuous operator, built over abstract carriers. -/
def linearIsometryEquivOperatorConjugate (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) :
    F →L[ℂ] F where
  toFun f := e (R (e.symm f))
  map_add' f g := by simp only [map_add]
  map_smul' a f := by simp only [map_smul]; rfl
  cont := e.continuous.comp (R.continuous.comp e.symm.continuous)

/-- Application is reduced only in the abstract normed-space context. -/
theorem linearIsometryEquivOperatorConjugate_apply
    (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (f : F) :
    linearIsometryEquivOperatorConjugate e R f = e (R (e.symm f)) := rfl

/-- Unit cancellation for the actual conjugated operator. -/
theorem linearIsometryEquivOperatorConjugate_unit
    (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (f : F) :
    e.symm (linearIsometryEquivOperatorConjugate e R f) = R (e.symm f) := by
  rw [linearIsometryEquivOperatorConjugate_apply, e.symm_apply_apply]

/-- Compactness of the literal function conjugate. -/
theorem isCompactOperator_linearIsometryEquiv_conjugate
    (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (hR : IsCompactOperator R) :
    IsCompactOperator (fun f : F => e (R (e.symm f))) := by
  have hpre : IsCompactOperator (fun f : F => R (e.symm f)) :=
    hR.comp_clm e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact hpre.continuous_comp e.continuous

/-- Function congruence transfers compactness without unfolding any
geometric Hilbert carrier or its canonical metric. -/
theorem linearIsometryEquivOperatorConjugate_isCompactOperator
    (e : E ≃ₗᵢ[ℂ] F) (R : E →L[ℂ] E) (hR : IsCompactOperator R) :
    IsCompactOperator (linearIsometryEquivOperatorConjugate e R) := by
  have hfun : (linearIsometryEquivOperatorConjugate e R : F → F) =
      fun f => e (R (e.symm f)) :=
    funext (linearIsometryEquivOperatorConjugate_apply e R)
  rw [hfun]
  exact isCompactOperator_linearIsometryEquiv_conjugate e R hR

end Conjugation

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedResolventComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H

/-- The actual general line resolvent lies in the genuine positive graph.
The adjoint witness is supplied directly through its established domain. -/
theorem complexFibreIntegratedWeakResolvent_mem_positiveGraph (g : E) :
    (R g, g - R g) ∈ (linearPMapActualComposition T (T).adjoint).graph := by
  rw [linearPMapActualComposition_graph]
  refine ⟨D (S g), ?_, ?_⟩
  · have h := complexFibreIntegratedGlobalGraph_mem_dbarGraph C σ hSmooth L P A H (S g)
    change (R g, D (S g)) ∈ (T).graph at h
    exact h
  · apply (LinearPMap.mem_graph_iff (T).adjoint).mpr
    refine ⟨⟨D (S g),
      complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain C σ hSmooth L P A H g⟩,
      rfl, ?_⟩
    exact complexFibreIntegratedWeakSolution_adjoint_derivative C σ hSmooth L P A H g

end ArithCoh.Archimedean
