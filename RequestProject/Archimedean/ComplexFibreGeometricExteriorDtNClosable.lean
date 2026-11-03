module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNSymmetry
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Topology.Algebra.Module.LinearPMap

set_option autoImplicit false

/-!
# Closability of the ORIGINAL geometric real exterior Dirichlet-to-Neumann

The preceding geometrically produced operator is symmetric on its
DENSE original real-Haar boundary domain. Symmetry, when combined with
domain density, gives a formal-adjoint inclusion into the genuine
Hilbert adjoint. The adjoint is closed in Mathlib; hence the original
geometric operator is closable, with a genuine smallest closed
extension.

This does NOT claim that its closure is self-adjoint, or define the
Friedrichs extension by fiat. It preserves both the actual original
compact-exterior boundary-normal relation and the real Hilbert-space
typing throughout.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricDtNClosableTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Use the genuine REAL inner product induced by the original COMPLEX
probability-Haar Hilbert space, i.e. the real part of its complex inner
product. Mathlib's original submodule inner product is then inherited
by the actual real-boundary fixed-point subspace. -/
local instance geometricDtNRealHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal

local instance geometricDtNRealBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E

local instance geometricDtNRealBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Symmetry expressed in Mathlib's ACTUAL real Hilbert inner product,
equivalently the real part of the pre-existing genuine complex Haar
inner product, not an independently postulated metric. -/
theorem complexFibreActualExteriorRealDtNRealOperator_formalSelfAdjoint
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).IsFormalAdjoint
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  intro v w
  have hs :=
    complexFibreActualExteriorRealDtNRealOperator_real_symmetric
      C σ hSmooth P A j b hBj w v
  change (inner ℂ (((T v : E) : HC)) ((w : E) : HC)).re =
    (inner ℂ (((v : E) : HC)) ((T w : E) : HC)).re
  exact (inner_re_symm (𝕜 := ℂ)
    ((T v : E) : HC) ((w : E) : HC)).trans hs

/-- The real Haar geometric DtN is contained in its genuine
unbounded Hilbert adjoint. This is derived from independently proved
mixed Green reciprocity and real trace-density, not from assuming
operator self-adjointness. -/
theorem complexFibreActualExteriorRealDtNRealOperator_le_adjoint
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    let T := complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj
    T ≤ LinearPMap.adjoint T := by
  dsimp only
  have hdense := complexFibreActualExteriorRealDtNRealOperator_denseDomain
    C σ hSmooth P A j b hBj
  have hs := complexFibreActualExteriorRealDtNRealOperator_formalSelfAdjoint
    C σ hSmooth P A j b hBj
  exact hs.le_adjoint hdense

/-- Main milestone: the actual densely defined positive symmetric
REAL exterior DtN is CLOSABLE. The closed adjoint supplies the
closed extension needed by Mathlib's closability API; no PDE
extension or Fourier spectral operator is supplied. -/
theorem complexFibreActualExteriorRealDtNRealOperator_isClosable
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).IsClosable := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hdense : Dense (T.domain : Set E) :=
    complexFibreActualExteriorRealDtNRealOperator_denseDomain
      C σ hSmooth P A j b hBj
  have hIncl : T ≤ LinearPMap.adjoint T :=
    complexFibreActualExteriorRealDtNRealOperator_le_adjoint
      C σ hSmooth P A j b hBj
  exact (LinearPMap.adjoint_isClosed hdense).isClosable.leIsClosable hIncl

/-- The genuine smallest closure of the original REAL geometric exterior
DtN has CLOSED graph. Symmetry is not being confused with
self-adjointness; this is only graph closedness. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure).IsClosed :=
  (complexFibreActualExteriorRealDtNRealOperator_isClosable
    C σ hSmooth P A j b hBj).closure_isClosed

/-- The smallest closed operator truly EXTENDS every original smooth
harmonic exterior boundary/normal graph pair, with no new normal
selected on the original geometric domain. -/
theorem complexFibreActualExteriorRealDtNRealOperator_le_closure
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj ≤
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure :=
  LinearPMap.le_closure _

end ArithCoh.Archimedean
end
