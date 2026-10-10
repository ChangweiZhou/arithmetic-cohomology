module

public import RequestProject.Archimedean.ComplexFibreIntegratedEigenGraphCore
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeIsometry

/-!
# Dense positive degree-one image of the actual resolvent basis

For every nonfixed degree-zero resolvent eigenvector v_i with eigenvalue
μ_i ≠ 1, the original graph derivative of its Riesz lift is
    D (S v_i) = μ_i • (dbar v_i).
The eigenvalue is nonzero by the already proved positivity of the
resolvent spectrum. Thus scaling individual generators does not change
their complex-linear span, and the existing graph-core density theorem
implies that the dbar images span densely the *actual closed range*.

All operators and domain witnesses below are the original constructed
integrated operators. This is not a degree-one Hilbert eigenbasis,
a degree-one heat trace, a Quillen determinant metric, or GAGA.
The proof is a focused continuation and requires a fresh Lean check.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance positiveOneSpanPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H

/-- The original degree-zero Laplacian eigenvector theorem supplies a
proof of membership in the literal unbounded dbar domain. -/
theorem complexFibreIntegratedResolventBasis_mem_dbarDomain (i : I) :
    (B i : E) ∈ (T).domain :=
  (complexFibreIntegratedResolventHilbertBasis_laplacian
    C σ hSmooth L P A H i).2.choose

/-- Apply the genuine partial Dolbeault operator to the basis element;
the domain witness comes from the already proved Laplacian eigenvector. -/
def complexFibreIntegratedNonfixedDbarBasisVector (i : {i : I // i.1 ≠ 1}) : F :=
  T ⟨B i.val, complexFibreIntegratedResolventBasis_mem_dbarDomain
    C σ hSmooth L P A H i.val⟩

/-- The old graph-core derivative and the actual Dolbeault basis image differ
by precisely the original nonzero resolvent eigenvalue. -/
theorem complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar
    (i : {i : I // i.1 ≠ 1}) :
    D (S (B i.val)) =
      i.val.1 • complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i := by
  let hdom := complexFibreIntegratedResolventBasis_mem_dbarDomain
    C σ hSmooth L P A H i.val
  let hRdom := complexFibreIntegratedWeakResolvent_mem_dbarDomain
    C σ hSmooth L P A H (B i.val)
  have hR : R (B i.val) = i.val.1 • B i.val :=
    Module.End.mem_eigenspace_iff.mp
      (complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P A H i.val)
  have hSmul :
      (⟨R (B i.val), hRdom⟩ : (T).domain) =
        i.val.1 • (⟨B i.val, hdom⟩ : (T).domain) := by
    apply Subtype.ext
    exact hR
  calc
    D (S (B i.val)) =
        T ⟨R (B i.val), hRdom⟩ :=
      (complexFibreIntegratedWeakResolvent_dbar C σ hSmooth L P A H (B i.val)).symm
    _ = T (i.val.1 • (⟨B i.val, hdom⟩ : (T).domain)) := congrArg T hSmul
    _ = i.val.1 • T ⟨B i.val, hdom⟩ := LinearPMap.map_smul T _ _
    _ = i.val.1 • complexFibreIntegratedNonfixedDbarBasisVector
        C σ hSmooth L P A H i := rfl

theorem complexFibreIntegratedNonfixedResolventEigenvalue_ne_zero
    (i : {i : I // i.1 ≠ 1}) : (i.val.1 : ℂ) ≠ 0 := by
  intro h
  have hp := complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos
    C σ hSmooth L P A H i.val
  rw [h] at hp
  norm_num at hp

/-- The original nonfixed eigensections map densely onto the actual closed
degree-one Dolbeault range. No spectral-completeness assumption is added. -/
theorem complexFibreIntegratedNonfixedDbarBasis_span_closure :
    (Submodule.span ℂ (Set.range
      (fun i : {i : I // i.1 ≠ 1} =>
        complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i))).topologicalClosure =
      LinearMap.range (D).toLinearMap := by
  have hs :
      Submodule.span ℂ (Set.range
        (fun i : {i : I // i.1 ≠ 1} => D (S (B i.val)))) =
      Submodule.span ℂ (Set.range
        (fun i : {i : I // i.1 ≠ 1} =>
          complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change D (S (B i.val)) ∈ Submodule.span ℂ
        (Set.range (fun j : {i : I // i.1 ≠ 1} =>
          complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H j))
      rw [complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i ∈
        Submodule.span ℂ (Set.range (fun j : {i : I // i.1 ≠ 1} => D (S (B j.val))))
      have hi := complexFibreIntegratedNonfixedResolventEigenvalue_ne_zero
        C σ hSmooth L P A H i
      have he := complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar
        C σ hSmooth L P A H i
      have hrecover :
          (i.val.1 : ℂ)⁻¹ • D (S (B i.val)) =
            complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H i := by
        rw [he, inv_smul_smul₀ hi]
      rw [← hrecover]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hs]
  exact complexFibreIntegratedNonfixedResolventBasis_derivative_span_closure
    C σ hSmooth L P A H

end ArithCoh.Archimedean
