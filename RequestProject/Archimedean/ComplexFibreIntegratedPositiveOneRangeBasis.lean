module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneOrthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOne

/-!
# A Hilbert basis of the genuine closed degree-one Dolbeault range

The actual degree-one ambient space F decomposes as the closed image
Q = range(dbar) together with the orthogonal harmonic kernel. The
normalized images of nonfixed degree-zero resolvent eigenvectors are
already proved (in the immediately preceding draft producer) to be
orthonormal in F and to have closure of span equal to Q.

This file *restricts them to Q* and constructs the honest Mathlib
HilbertBasis of Q. It does not require finite dimensionality of Q^orth
or construct a Hilbert basis of that harmonic complement.

The only topology bridge is the elementary fact that a subset of Q
whose ambient closure is Q is dense in the subtype Q, using
`Subtype.dense_iff`. Thus there are no new spectral-completeness
or regularity assumptions.

DRAFT: Requires focused compilation and #print axioms; not kernel-checked.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance positiveOneRangeBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "Q" => LinearMap.range (D).toLinearMap
local notation "raw" => complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H
local notation "unitOne" => complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H

local instance positiveOneRangeBasisClosed : IsClosed (Q : Set F) :=
  complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H

local instance positiveOneRangeBasisComplete : CompleteSpace Q :=
  (complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H).completeSpace_coe

/-- Every original nonfixed dbar image is in the *actual* graph derivative
range, by the separately proved equality of the graph and partial-operator
ranges. -/
theorem complexFibreIntegratedNonfixedDbarBasis_mem_closedRange
    (i : {i : I // i.1 ≠ 1}) : raw i ∈ Q := by
  have hT : raw i ∈ LinearMap.range (T).toFun :=
    ⟨⟨B i.val, complexFibreIntegratedResolventBasis_mem_dbarDomain
      C σ hSmooth L P A H i.val⟩, rfl⟩
  rw [← complexFibreIntegratedDbarOperator_linear_range_eq C σ hSmooth L P A H]
  exact hT

theorem complexFibreIntegratedNormalizedOneVector_mem_closedRange
    (i : {i : I // i.1 ≠ 1}) : unitOne i ∈ Q := by
  unfold complexFibreIntegratedNormalizedOneVector
  exact (Q).smul_mem _ (complexFibreIntegratedNonfixedDbarBasis_mem_closedRange
    C σ hSmooth L P A H i)

/-- The same normalized vectors, now regarded as vectors of the genuine
closed degree-one image, equipped with its inherited Hilbert metric. -/
def complexFibreIntegratedPositiveOneRangeVector (i : {i : I // i.1 ≠ 1}) : Q :=
  ⟨unitOne i, complexFibreIntegratedNormalizedOneVector_mem_closedRange
    C σ hSmooth L P A H i⟩

/-- Orthonormality is inherited exactly by the closed Hilbert subspace. -/
theorem complexFibreIntegratedPositiveOneRangeVector_orthonormal :
    Orthonormal ℂ (complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H) := by
  constructor
  · intro i
    change ‖unitOne i‖ = 1
    exact complexFibreIntegratedNormalizedOneVector_norm C σ hSmooth L P A H i
  · intro i j hij
    change ⟪unitOne i, unitOne j⟫_ℂ = 0
    exact complexFibreIntegratedNormalizedOneVector_inner_zero
      C σ hSmooth L P A H i j hij

/-- Span of the vectors restricted to Q maps to the previously computed
span of the same vectors in F. -/
theorem complexFibreIntegratedPositiveOneRangeVector_map_span :
    (Submodule.span ℂ (Set.range
      (complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H))).map (Q).subtype =
        Submodule.span ℂ (Set.range unitOne) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H i,
      ⟨i, rfl⟩, rfl⟩

/-- The normalized nonfixed images are dense *inside Q*. No hypothesis
on the dimension of the harmonic orthogonal complement is used. -/
theorem complexFibreIntegratedPositiveOneRangeVector_span_closure :
    (Submodule.span ℂ (Set.range
      (complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H))).topologicalClosure =
        ⊤ := by
  let S : Submodule ℂ Q :=
    Submodule.span ℂ (Set.range
      (complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H))
  have hm : S.map (Q).subtype = Submodule.span ℂ (Set.range unitOne) :=
    complexFibreIntegratedPositiveOneRangeVector_map_span C σ hSmooth L P A H
  have himage :
      ((Subtype.val : Q → F) '' (S : Set Q)) =
        (Submodule.span ℂ (Set.range unitOne) : Set F) := by
    change (S.map (Q).subtype : Set F) = _
    exact congrArg (fun M : Submodule ℂ F => (M : Set F)) hm
  have hdense : Dense (S : Set Q) := by
    apply (Subtype.dense_iff).mpr
    intro x hx
    change x ∈ closure ((Subtype.val : Q → F) '' (S : Set Q))
    rw [himage]
    change x ∈ (Submodule.span ℂ (Set.range unitOne)).topologicalClosure
    rw [complexFibreIntegratedNormalizedOneVector_span_closure C σ hSmooth L P A H]
    exact hx
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense

/-- The genuine degree-one closed range has an explicit, constructed
Hilbert basis. A full basis of F requires a separate harmonic-kernel
construction, which is not claimed. -/
def complexFibreIntegratedPositiveOneRangeHilbertBasis :
    HilbertBasis {i : I // i.1 ≠ 1} ℂ Q :=
  HilbertBasis.mk
    (complexFibreIntegratedPositiveOneRangeVector_orthonormal C σ hSmooth L P A H)
    (by
      rw [complexFibreIntegratedPositiveOneRangeVector_span_closure C σ hSmooth L P A H])

@[simp] theorem complexFibreIntegratedPositiveOneRangeHilbertBasis_apply
    (i : {i : I // i.1 ≠ 1}) :
    complexFibreIntegratedPositiveOneRangeHilbertBasis C σ hSmooth L P A H i =
      complexFibreIntegratedPositiveOneRangeVector C σ hSmooth L P A H i :=
  congrFun (HilbertBasis.coe_mk _ _) i

end ArithCoh.Archimedean
