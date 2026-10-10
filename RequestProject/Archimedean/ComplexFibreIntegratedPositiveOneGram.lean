module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpan
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Exact Gram matrix of the genuine degree-one Dolbeault eigenvectors

The original compact-resolvent Hilbert basis `B i` in the degree-zero
integrated L² space belongs to the literal domain of the unbounded dbar
operator. The earlier Laplacian-eigenvector construction also supplies
domain membership for its adjoint on `dbar (B i)`.

The formal adjoint identity and the ACTUAL degree-zero eigenvector
equation give the exact complex Gram matrix

  <dbar (B i), dbar (B j)> = lambda_i • (if i = j then 1 else 0),

where lambda_i = (Re(mu_i))^(-1)-1 is real. Consequently distinct
nonfixed degree-one vectors are orthogonal. This calculation is the
required input for normalizing their norms and combining the already
proved dense range span into an orthonormal Hilbert basis of the closed
range.

No degree-one spectral completeness, finite harmonic kernel, GAGA,
heat-trace equality or geometric Quillen metric is asserted here.

DRAFT: Requires fresh Lean compilation and #print axioms audit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance positiveOneGramPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H

/-- The actual original differential on the domain-exact resolvent eigenbasis. -/
def complexFibreIntegratedDbarBasisVector (i : I) : F :=
  T ⟨B i, complexFibreIntegratedResolventBasis_mem_dbarDomain
    C σ hSmooth L P A H i⟩

/-- The exact Gram matrix: formal adjointness + the original Laplacian
eigenvalue equation + degree-zero orthonormality. -/
theorem complexFibreIntegratedDbarBasis_inner (i j : I) :
    ⟪complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H i,
      complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H j⟫_ℂ =
        (ev i) • (if i = j then (1 : ℂ) else 0) := by
  classical
  obtain ⟨hiDom, hiAdj, hiEig⟩ :=
    (complexFibreIntegratedResolventHilbertBasis_laplacian
      C σ hSmooth L P A H i).2
  let hjDom := complexFibreIntegratedResolventBasis_mem_dbarDomain
    C σ hSmooth L P A H j
  have hformal :=
    LinearPMap.adjoint_isFormalAdjoint
      (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
      ⟨T ⟨B i, hiDom⟩, hiAdj⟩ ⟨B j, hjDom⟩
  have hiEq :
      (⟨B i, complexFibreIntegratedResolventBasis_mem_dbarDomain
        C σ hSmooth L P A H i⟩ : (T).domain) = ⟨B i, hiDom⟩ :=
    Subtype.ext rfl
  have ho : ⟪B i, B j⟫_ℂ = if i = j then (1 : ℂ) else 0 :=
    (orthonormal_iff_ite.mp (B).orthonormal) i j
  unfold complexFibreIntegratedDbarBasisVector
  rw [hiEq]
  calc
    ⟪T ⟨B i, hiDom⟩, T ⟨B j, hjDom⟩⟫_ℂ =
        ⟪(T).adjoint ⟨T ⟨B i, hiDom⟩, hiAdj⟩, B j⟫_ℂ :=
      hformal.symm
    _ = ⟪(ev i : ℂ) • (B i : E), (B j : E)⟫_ℂ := by rw [hiEig]
    _ = (ev i) • ⟪B i, B j⟫_ℂ :=
      inner_smul_real_left (B i : E) (B j : E) (ev i)
    _ = (ev i) • (if i = j then (1 : ℂ) else 0) := by rw [ho]

/-- The original dbar images of different nonfixed basis indices are orthogonal.
No normalized basis or heat-trace assumption is used. -/
theorem complexFibreIntegratedNonfixedDbarBasis_inner_zero
    (i j : {i : I // i.1 ≠ 1}) (hij : i ≠ j) :
    ⟪complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i,
      complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H j⟫_ℂ = 0 := by
  have hv : i.val ≠ j.val := by
    intro h
    exact hij (Subtype.ext h)
  change ⟪complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H i.val,
    complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H j.val⟫_ℂ = 0
  simpa only [if_neg hv, smul_zero] using
    complexFibreIntegratedDbarBasis_inner C σ hSmooth L P A H i.val j.val

end ArithCoh.Archimedean
