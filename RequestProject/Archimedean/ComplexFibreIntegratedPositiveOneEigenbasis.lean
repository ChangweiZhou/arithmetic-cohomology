module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneRangeBasis

/-!
# Domain-exact positive spectral decomposition of the original TT* operator

The normalized vectors forming the proposed Hilbert basis of the closed
degree-one Dolbeault range are ACTUAL eigenvectors of `T T.adjoint`.
We obtain this from the previously proved domain-exact positive-eigenspace
equivalence; no heat semigroup or arbitrary diagonal replacement operator
is used. Each eigenvector retains the two literal unbounded domain
conditions, and its eigenvalue equals that of the corresponding original
degree-zero resolvent mode.

This does not add an assumption about the degree-one harmonic kernel.
It is also not a full degree-one heat operator / geometric Quillen theorem.

DRAFT: dependent on predecessor proofs; requires focused Lean compilation.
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

local instance positiveOneEigenbasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "Q" => LinearMap.range (D).toLinearMap
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "E0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedWeakOneLaplacianEigenspace C σ hSmooth L P A H
local notation "raw" => complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H
local notation "unitOne" => complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H

/-- The genuine original degree-zero basis vector is in the literal
unbounded Laplacian eigenspace, including domain membership. -/
theorem complexFibreIntegratedResolventBasis_mem_originalLaplacianEigenspace (i : I) :
    B i ∈ E0 (ev i : ℂ) :=
  ((complexFibreIntegratedWeakLaplacianEigenvector_iff
    C σ hSmooth L P A H (ev i : ℂ) (B i)).mp
      (complexFibreIntegratedResolventHilbertBasis_laplacian
        C σ hSmooth L P A H i)).2

/-- Its original dbar image belongs to the actual degree-one `T T*`
eigenspace. This reuses the proved domain-exact equivalence, rather
than constructing a new spectral predicate. -/
theorem complexFibreIntegratedNonfixedDbarBasis_mem_oneEigenspace
    (i : {i : I // i.1 ≠ 1}) :
    raw i ∈ E1 (ev i.val : ℂ) := by
  have hp := complexFibreIntegratedNonfixedBasis_laplacian_pos
    C σ hSmooth L P A H i
  have hne : (ev i.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let x : E0 (ev i.val : ℂ) :=
    ⟨B i.val,
      complexFibreIntegratedResolventBasis_mem_originalLaplacianEigenspace
        C σ hSmooth L P A H i.val⟩
  let U := complexFibreIntegratedNonzeroDegreeEigenspaceEquiv
    C σ hSmooth L P A H (ev i.val : ℂ) hne
  have hx : (x : E) ∈ (T).domain :=
    complexFibreIntegratedResolventBasis_mem_dbarDomain
      C σ hSmooth L P A H i.val
  have himage : (U x : F) ∈ E1 (ev i.val : ℂ) := (U x).property
  have happly : (U x : F) = T ⟨(x : E), hx⟩ :=
    complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_apply
      C σ hSmooth L P A H (ev i.val : ℂ) hne x hx
  rw [happly] at himage
  exact himage

/-- Normalizing an eigenvector by a nonzero scalar preserves its actual
domain-sensitive degree-one eigenvalue equation. -/
theorem complexFibreIntegratedNormalizedOneVector_mem_oneEigenspace
    (i : {i : I // i.1 ≠ 1}) :
    unitOne i ∈ E1 (ev i.val : ℂ) := by
  unfold complexFibreIntegratedNormalizedOneVector
  exact (E1 (ev i.val : ℂ)).smul_mem _
    (complexFibreIntegratedNonfixedDbarBasis_mem_oneEigenspace
      C σ hSmooth L P A H i)

/-- Every proposed positive-range Hilbert-basis vector is an eigenvector of
the ORIGINAL unbounded degree-one Dolbeault Laplacian, not an auxiliary
diagonal operator with matching eigenvalues. -/
theorem complexFibreIntegratedPositiveOneRangeHilbertBasis_mem_oneEigenspace
    (i : {i : I // i.1 ≠ 1}) :
    ((complexFibreIntegratedPositiveOneRangeHilbertBasis
      C σ hSmooth L P A H i : Q) : F) ∈ E1 (ev i.val : ℂ) := by
  rw [complexFibreIntegratedPositiveOneRangeHilbertBasis_apply
    C σ hSmooth L P A H i]
  exact complexFibreIntegratedNormalizedOneVector_mem_oneEigenspace
    C σ hSmooth L P A H i

/-- In explicit form, each positive-degree-one basis vector is in the
domain of `T*`, its image is in the domain of `T`, and the literal
composition evaluates to lambda times that same vector. -/
theorem complexFibreIntegratedPositiveOneRangeHilbertBasis_actualEigenEquation
    (i : {i : I // i.1 ≠ 1}) :
    ∃ hy : (((complexFibreIntegratedPositiveOneRangeHilbertBasis
          C σ hSmooth L P A H i : Q) : F)) ∈ (T).adjoint.domain,
      ∃ hx : (T).adjoint ⟨((complexFibreIntegratedPositiveOneRangeHilbertBasis
          C σ hSmooth L P A H i : Q) : F), hy⟩ ∈ (T).domain,
        T ⟨(T).adjoint ⟨((complexFibreIntegratedPositiveOneRangeHilbertBasis
          C σ hSmooth L P A H i : Q) : F), hy⟩, hx⟩ =
          (ev i.val : ℂ) •
            ((complexFibreIntegratedPositiveOneRangeHilbertBasis
              C σ hSmooth L P A H i : Q) : F) :=
  (complexFibreIntegratedWeakOneLaplacianEigenspace_mem C σ hSmooth L P A H
    (ev i.val : ℂ)
    ((complexFibreIntegratedPositiveOneRangeHilbertBasis
      C σ hSmooth L P A H i : Q) : F)).mp
    (complexFibreIntegratedPositiveOneRangeHilbertBasis_mem_oneEigenspace
      C σ hSmooth L P A H i)

end ArithCoh.Archimedean
