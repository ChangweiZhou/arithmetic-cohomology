module

public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneHilbertBasis
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneEigenbasis
public import RequestProject.Archimedean.ComplexFibreIntegratedOneZeroEigenspace

/-!
# Full degree-one eigenbasis of the ORIGINAL unbounded TT* operator

The positive part is the normalized original dbar image of the
accepted degree-zero resolvent eigenvectors. The zero part is a finite
orthonormal basis of the harmonic kernel already proved finite in
ComplexFibreIntegratedFiniteWeakH1. Both are actual vectors of the
original degree-one integrated form Hilbert space.

The preceding draft proves orthonormality/completeness of their union.
This file proves that *every* vector of that full family lies in the
literal domain-sensitive eigenspace of the original TT*: positive
eigenvalues for nonfixed modes and eigenvalue zero for harmonic modes.

Consequently, once these drafts pass Lean checking, the original
degree-one operator has a complete pure-point eigenbasis with a finite
zero eigenspace and the same nonzero spectrum/multiplicities as degree
zero. No auxiliary diagonal operator is substituted for TT*.

Actual heat-semigroup functional calculus and geometric Quillen/GAGA
identifications remain separate tasks.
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

local instance fullOneSpectrumPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Q" => LinearMap.range (ContinuousLinearMap.toLinearMap (D))
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedWeakOneLaplacianEigenspace C σ hSmooth L P A H

local instance fullOneSpectrumHarmonicFinite :
    FiniteDimensional ℂ (Qᗮ) :=
  complexFibreIntegratedDbarRange_orthogonal_finiteDimensional C σ hSmooth L P A H

/-- The explicit spectral label of each full degree-one Hilbert basis
vector. The harmonic component receives eigenvalue exactly zero. -/
def complexFibreIntegratedFullOneEigenvalue :
    ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H → ℝ
  | Sum.inl i => ev i.val
  | Sum.inr _ => 0

@[simp] theorem complexFibreIntegratedFullOneEigenvalue_positive
    (i : {i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H //
      i.1 ≠ 1}) :
    complexFibreIntegratedFullOneEigenvalue
      C σ hSmooth L P A H (Sum.inl i) = ev i.val := rfl

@[simp] theorem complexFibreIntegratedFullOneEigenvalue_harmonic
    (j : Fin (Module.finrank ℂ (Qᗮ))) :
    complexFibreIntegratedFullOneEigenvalue
      C σ hSmooth L P A H (Sum.inr j) = 0 := rfl

/-- The entire proposed full Hilbert basis consists of literal eigenvectors
of the original unbounded degree-one Laplacian, including both operator
domain conditions via the existing E1 predicate. -/
theorem complexFibreIntegratedFullOneHilbertBasis_mem_originalEigenspace
    (i : ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H) :
    complexFibreIntegratedFullOneHilbertBasis C σ hSmooth L P A H i ∈
      E1 ((complexFibreIntegratedFullOneEigenvalue C σ hSmooth L P A H i : ℝ) : ℂ) := by
  rw [complexFibreIntegratedFullOneHilbertBasis_apply C σ hSmooth L P A H i]
  cases i with
  | inl i =>
      change ((complexFibreIntegratedPositiveOneRangeHilbertBasis
          C σ hSmooth L P A H i :
            LinearMap.range (ContinuousLinearMap.toLinearMap (D))) : F) ∈ E1 (ev i.val : ℂ)
      exact complexFibreIntegratedPositiveOneRangeHilbertBasis_mem_oneEigenspace
        C σ hSmooth L P A H i
  | inr j =>
      have h0 := complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal
        C σ hSmooth L P A H
      change (((stdOrthonormalBasis ℂ (Qᗮ) j : Qᗮ) : F)) ∈ E1 (0 : ℂ)
      rw [h0]
      exact (stdOrthonormalBasis ℂ (Qᗮ) j).property

end ArithCoh.Archimedean
