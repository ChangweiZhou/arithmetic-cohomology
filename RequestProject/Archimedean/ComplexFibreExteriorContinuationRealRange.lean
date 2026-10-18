module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationRealL2Full

set_option autoImplicit false

/-!
# The full original exterior restriction is a REAL Haar-L² contraction

Real-L² density and the original two-circle estimate already construct
the full-domain real-linear outer restriction. This file uses genuine
real-valued Cartesian circle traces and closure to show that its
outputs are also REAL-valued. Thus there is no ambient-complex
codomain surrogate: the actual outer restriction is an everywhere
defined norm-at-most-one endomorphism of the real Haar boundary space.

The original mean-zero/constant-mode equation also survives completion.
No imaginary complexification or inward analytic continuation is
asserted. The genuine geometric unbounded DtN graph core is separate.

Source-only candidate; no Lean compilation or axiom audit executed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H
local notation "E" => realBoundarySubspace

local instance fullRealContinuationRangeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Every point of the independently constructed completed REAL
continuation range still has a genuinely real-valued outer trace.
The proof uses an ORIGINAL harmonic exterior representative on the
dense inner range and closedness of the real Haar boundary subspace. -/
theorem complexFibreExteriorContinuationClosure_output_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : (Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph
        C σ hSmooth P A j a b hBj)).topologicalClosure) :
    complexFibreExteriorContinuationClosure
      C σ hSmooth P A j a b hBj hab z ∈ E := by
  let G : Submodule ℝ (HC × HC) :=
    complexFibreExteriorContinuationGraph
      C σ hSmooth P A j a b hBj
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC) G
  let R : D →L[ℝ] HC :=
    complexFibreExteriorContinuationRestriction
      C σ hSmooth P A j a b hBj hab
  let B : D.topologicalClosure →L[ℝ] HC :=
    complexFibreExteriorContinuationClosure
      C σ hSmooth P A j a b hBj hab
  have hClosed : IsClosed {w : D.topologicalClosure | B w ∈ E} :=
    realBoundarySubspace_isClosed.preimage B.continuous
  have hCore (x : D) :
      B (Submodule.inclusion D.le_topologicalClosure x) ∈ E := by
    have hgraph : (x.val, R x) ∈ G :=
      complexFibreExteriorContinuationRestriction_graph
        C σ hSmooth P A j a b hBj hab x
    obtain ⟨f, hf⟩ := hgraph
    have hOuter :
        R x = complexFibreScalarCircleTraceLinearMap
          C σ hSmooth j b hBj b
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth) := by
      exact (congrArg Prod.snd hf).symm
    have hReal : R x ∈ E := by
      rw [hOuter]
      exact roundDiskTrace_mem_realBoundarySubspace
        (complexFibreScalarRealDiskField C σ hSmooth
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
          j b hBj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
          j b hBj) b
    rw [complexFibreExteriorContinuationClosure_eq
      C σ hSmooth P A j a b hBj hab x]
    exact hReal
  exact (complexFibreExteriorContinuation_domain_dense
    C σ hSmooth P A j a b hBj).induction hCore hClosed z

/-- Reality of the FULL real-L² outer restriction, not just of
the original smooth-trace relation. -/
theorem complexFibreExteriorContinuationFullRealL2_output_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    complexFibreExteriorContinuationFullRealL2
      C σ hSmooth P A j a b hab hBj x ∈ E := by
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)
  have hEq : D.topologicalClosure = E :=
    complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
      C σ hSmooth P A j a b hab hBj
  have hSub : E ≤ D.topologicalClosure := by rw [hEq]
  let i : E →ₗ[ℝ] D.topologicalClosure := Submodule.inclusion hSub
  let iC : E →L[ℝ] D.topologicalClosure :=
    i.mkContinuous 1 (by
      intro z
      change ‖(z : HC)‖ ≤ 1 * ‖z‖
      simp)
  change (complexFibreExteriorContinuationClosure
    C σ hSmooth P A j a b hBj hab) (iC x) ∈ E
  exact complexFibreExteriorContinuationClosure_output_real
    C σ hSmooth P A j a b hab hBj (iC x)

/-- THE ORIGINAL geometric E_R^{-1} on all real-valued Haar L².
The domain AND codomain are the actual real closed subspace; the
inner-to-outer restriction remains the bounded direction. -/
noncomputable def complexFibreExteriorContinuationFullRealEndomorphism
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    E →L[ℝ] E :=
  (complexFibreExteriorContinuationFullRealL2
    C σ hSmooth P A j a b hab hBj).codRestrict E
      (complexFibreExteriorContinuationFullRealL2_output_real
        C σ hSmooth P A j a b hab hBj)

/-- The actual complete real-to-real outer restriction is a
norm-one contraction, with NO inward continuation claim. -/
theorem complexFibreExteriorContinuationFullRealEndomorphism_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    ‖complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj x‖ ≤ ‖x‖ := by
  change ‖complexFibreExteriorContinuationFullRealL2
      C σ hSmooth P A j a b hab hBj x‖ ≤ ‖x‖
  exact complexFibreExteriorContinuationFullRealL2_norm_le
    C σ hSmooth P A j a b hab hBj x

/-- The original zero Fourier mode is preserved after extending the
real-valued inverse-direction outer restriction to ALL real Haar L².
In particular, the genuine mean-zero sector is invariant. The
constant-mode normalization is not silently dropped in Proposition 3.5. -/
theorem complexFibreExteriorContinuationFullReal_coeff_zero_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    coeff ((complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj x : E) : HC) 0 =
      coeff ((x : E) : HC) 0 := by
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)
  have hEq : D.topologicalClosure = E :=
    complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
      C σ hSmooth P A j a b hab hBj
  have hSub : E ≤ D.topologicalClosure := by rw [hEq]
  let i : E →ₗ[ℝ] D.topologicalClosure := Submodule.inclusion hSub
  let iC : E →L[ℝ] D.topologicalClosure :=
    i.mkContinuous 1 (by
      intro z
      change ‖(z : HC)‖ ≤ 1 * ‖z‖
      simp)
  have hMean :=
    complexFibreExteriorContinuationClosure_coeff_zero_eq
      C σ hSmooth P A j a b hBj hab (iC x)
  have hVal : ((iC x : D.topologicalClosure) : HC) = (x : HC) := rfl
  rw [hVal] at hMean
  change coeff ((complexFibreExteriorContinuationClosure
    C σ hSmooth P A j a b hBj hab) (iC x)) 0 =
      coeff (x : HC) 0
  exact hMean

/-- Mean-zero real input has mean-zero real output under the genuine
completed exterior outer restriction, with no assumed restriction
formula on arbitrary complex boundary data. -/
theorem complexFibreExteriorContinuationFullReal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) (hx : coeff ((x : E) : HC) 0 = 0) :
    coeff ((complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj x : E) : HC) 0 = 0 := by
  rw [complexFibreExteriorContinuationFullReal_coeff_zero_eq
    C σ hSmooth P A j a b hab hBj x, hx]

end ArithCoh.Archimedean
end
