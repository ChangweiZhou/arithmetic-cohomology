module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNShiftRange
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option autoImplicit false

/-!
Wentworth 2008 §3: the precise weak Robin deficiency gate for the
actual geometric exterior real Dirichlet-to-Neumann operator.

For the original nonnegative closed DtN graph G, the shift
(v,n) ↦ v+n has closed range. The only additional geometric
input used below is: any y annihilating ALL shifted original
smooth harmonic boundary/normal pairs belongs to the minimal
closed DtN domain. This condition is NOT asserted here.

We also identify such y with a genuine (-1)-eigenvector of
the Hilbert adjoint of the original densely defined DtN.
No PDE regularity, self-adjointness or determinant theorem is assumed.
The source has not yet been kernel compiled.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean
namespace GeometricShiftRange

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- A weak Robin defect that is itself the value of a positive
closed graph pair must vanish; closed range then gives surjectivity. -/
theorem graphSum_surjective_of_defect_regular
    (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (hRegular : ∀ y : V,
      (∀ p : G, inner ℝ y (p.val.1 + p.val.2) = 0) →
        ∃ p : G, p.val.1 = y) :
    Function.Surjective (graphSum G) := by
  let R : Submodule ℝ V := (graphSum G).range
  have hOrth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hWeak (p : G) : inner ℝ y (p.val.1 + p.val.2) = 0 := by
      have hp : graphSum G p ∈ R := ⟨p, rfl⟩
      have hz := (R.mem_orthogonal' y).mp hy (graphSum G p) hp
      simpa only [graphSum_apply] using hz
    obtain ⟨p, hp⟩ := hRegular y hWeak
    have hGreen : 0 ≤ inner ℝ y p.val.2 := by
      simpa only [hp] using hPositive p
    have hRobin := hWeak p
    rw [hp, inner_add_right, real_inner_self_eq_norm_sq] at hRobin
    have hnorm2 : ‖y‖ ^ 2 ≤ 0 := by linarith
    have hnorm : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    exact norm_eq_zero.mp hnorm
  have hDense : R.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff R).2 hOrth
  exact graphSum_surjective_of_dense G hClosed hPositive hDense

/-- It suffices to test weak defects on the ORIGINAL smooth graph G₀.
No assertion of geometric Robin solvability is used. -/
theorem graphSum_surjective_of_core_defect_regular
    (G₀ G : Submodule ℝ (V × V))
    (hCore : G₀ ≤ G)
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (hRegular : ∀ y : V,
      (∀ p : G₀, inner ℝ y (p.val.1 + p.val.2) = 0) →
        ∃ p : G, p.val.1 = y) :
    Function.Surjective (graphSum G) := by
  apply graphSum_surjective_of_defect_regular G hClosed hPositive
  intro y hy
  apply hRegular y
  intro p
  exact hy ⟨p.val, hCore p.property⟩

end GeometricShiftRange

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricShiftDefectTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricShiftDefectHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricShiftDefectBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricShiftDefectBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The annihilator of ORIGINAL geometric smooth harmonic exterior
boundary values plus their true radius-scaled exterior normals. -/
def complexFibreActualExteriorRealRobinDefect
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) : Prop :=
  ∀ p : (complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj).graph,
      inner ℝ y (p.val.1 + p.val.2) = 0

/-- The exact missing original-surface elliptic regularity gate:
if each geometric weak Robin defect is in the MINIMAL closed DtN
domain, then the genuine closed shift is onto. -/
theorem complexFibreActualExteriorRealDtNClosedShift_surjective_of_weakRobin_regularity
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hRegular : ∀ y : E,
      complexFibreActualExteriorRealRobinDefect
        C σ hSmooth P A j b hBj y →
      y ∈ (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure.domain) :
    Function.Surjective (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hCore : T.graph ≤ T.closure.graph :=
    LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
  have hClosed : IsClosed (T.closure.graph : Set (E × E)) :=
    complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj
  have hPositive : ∀ p : T.closure.graph,
      0 ≤ inner ℝ p.val.1 p.val.2 :=
    complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj
  have hGeomReg (y : E)
      (hy : ∀ p : T.graph, inner ℝ y (p.val.1 + p.val.2) = 0) :
      ∃ p : T.closure.graph, p.val.1 = y := by
    have hyDom : y ∈ T.closure.domain := hRegular y hy
    let z : T.closure.domain := ⟨y, hyDom⟩
    exact ⟨⟨((z : E), T.closure z), T.closure.mem_graph z⟩, rfl⟩
  change Function.Surjective (GeometricShiftRange.graphSum T.closure.graph)
  exact GeometricShiftRange.graphSum_surjective_of_core_defect_regular
    T.graph T.closure.graph hCore hClosed hPositive hGeomReg

/-- Exact mathematical identification, not an assumed adjoint bound:
weak Robin defects equal genuine -1 eigenvectors of the original
dense real Hilbert adjoint. -/
theorem complexFibreActualExteriorRealRobinDefect_iff_adjoint_negative_one
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) :
    complexFibreActualExteriorRealRobinDefect
      C σ hSmooth P A j b hBj y ↔
      ∃ hy : y ∈ (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).adjoint.domain,
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j b hBj).adjoint ⟨y, hy⟩ = -y := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hDense : Dense (T.domain : Set E) :=
    complexFibreActualExteriorRealDtNRealOperator_denseDomain
      C σ hSmooth P A j b hBj
  constructor
  · intro hw
    have hWeak : ∀ p : T.graph,
        inner ℝ y (p.val.1 + p.val.2) = 0 := hw
    have hRepresent (x : T.domain) :
        inner ℝ (-y) (x : E) = inner ℝ y (T x) := by
      have h := hWeak ⟨((x : E), T x), T.mem_graph x⟩
      change inner ℝ y ((x : E) + T x) = 0 at h
      rw [inner_add_right] at h
      rw [inner_neg_left]
      linarith
    have hy : y ∈ T.adjoint.domain :=
      T.mem_adjoint_domain_of_exists y ⟨-y, hRepresent⟩
    exact ⟨hy, T.adjoint_apply_eq hDense ⟨y, hy⟩ hRepresent⟩
  · rintro ⟨hy, hEigen⟩
    intro p
    obtain ⟨x, hx, hn⟩ := (T.mem_graph_iff).mp p.property
    have hFormal := (T.adjoint_isFormalAdjoint hDense) ⟨y, hy⟩ x
    rw [hEigen, inner_neg_left] at hFormal
    have hWeak : inner ℝ y ((x : E) + T x) = 0 := by
      rw [inner_add_right]
      linarith
    rw [← hx, ← hn]
    exact hWeak

/-- Sufficient local elliptic input: only negative-one eigenvectors of
the actual adjoint need be regular in the original minimal closed
geometric domain, not all boundary L² data. -/
theorem complexFibreActualExteriorRealDtNClosedShift_surjective_of_adjoint_defect_regular
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hRegular : ∀ (y : E)
        (hy : y ∈ (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j b hBj).adjoint.domain),
        (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j b hBj).adjoint ⟨y, hy⟩ = -y →
        y ∈ (complexFibreActualExteriorRealDtNRealOperator
          C σ hSmooth P A j b hBj).closure.domain) :
    Function.Surjective (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj) := by
  apply complexFibreActualExteriorRealDtNClosedShift_surjective_of_weakRobin_regularity
    C σ hSmooth P A j b hBj
  intro y hw
  obtain ⟨hy, hEigen⟩ :=
    (complexFibreActualExteriorRealRobinDefect_iff_adjoint_negative_one
      C σ hSmooth P A j b hBj y).mp hw
  exact hRegular y hy hEigen

end ArithCoh.Archimedean
end
