module

public import RequestProject.Archimedean.ComplexFibreAreaScalingTransportedResolventBasis
public import RequestProject.Archimedean.ComplexFibreAreaScalingLaplacianEigen

/-!
# M2: the genuinely transported basis is an eigenfamily of the scaled
# ORIGINAL unbounded Laplacian

This module connects TWO independently constructed and audited producers
now present on main:
- the original compact-resolvent Hilbert basis B_A, whose vectors satisfy
  the domain-exact eigen-equation for the literal T_A* T_A;
- the actual completed Hilbert unitary U_c and its transported COMPLETE
  Hilbert basis B' = U_c B_A on the literal cA Hilbert space.

The original domain-exact spectral scaling theorem then shows every B'_i
lies in the genuine T_(cA)* T_(cA) eigenspace for lambda_i/c. There is
no independently postulated hscale relation or bijection between arbitrary
Hilbert-basis index sets. This is not yet a theorem identifying the
scaled geometric heat semigroup, its trace or the Quillen norm.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualTransportedBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H

/-- Each original resolvent-basis vector is in the original unbounded
Laplacian eigenspace. This is the actual domain-exact theorem already
proved by the geometric compact-resolvent branch. -/
theorem complexFibreOriginalResolventBasis_mem_originalLaplacian
    (i : I) :
    B i ∈ complexFibreIntegratedWeakLaplacianEigenspace
      C σ hSmooth L P A H ((ev i : ℝ) : ℂ) := by
  exact ((complexFibreIntegratedWeakLaplacianEigenvector_iff
    C σ hSmooth L P A H ((ev i : ℝ) : ℂ) (B i)).mp
      (complexFibreIntegratedResolventHilbertBasis_laplacian
        C σ hSmooth L P A H i)).2

/-- The **genuine transported complete Hilbert-basis vector** belongs
to the domain-exact eigenspace of the ORIGINAL rescaled T* T, with
eigenvalue lambda_i/c. No independent spectral-array assumption. -/
theorem complexFibreAreaScaleTransportedBasis_mem_originalScaledLaplacian
    (i : I) :
    BT i ∈ complexFibreIntegratedWeakLaplacianEigenspace
      C σ hSmooth L P A1 H (((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ)) := by
  rw [complexFibreAreaScaleTransportedResolventHilbertBasis_apply
    C σ hSmooth L P A H c hc i]
  exact complexFibreIntegratedWeakLaplacianEigen_areaScale_forward
    C σ hSmooth L P A H c hc ((ev i : ℝ) : ℂ) (B i)
      (complexFibreOriginalResolventBasis_mem_originalLaplacian
        C σ hSmooth L P A H i)

/-- Real nonnegative eigenvalues remain away from the resolvent singularity
under positive constant area scaling. -/
theorem realAreaScale_laplacianShift_ne_zero
    (c0 : ℝ) (hc0 : 0 < c0) (lam : ℝ) (hlam : 0 ≤ lam) :
    (1 : ℂ) + (c0 : ℂ)⁻¹ * (lam : ℂ) ≠ 0 := by
  have hpos : 0 < (1 : ℝ) + c0⁻¹ * lam := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact mul_nonneg (inv_nonneg.mpr hc0.le) hlam
  have hz : (((1 : ℝ) + c0⁻¹ * lam : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  simpa only [Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_inv] using hz

/-- The complete transported basis vectors belong to the eigenspaces of
the ACTUAL scaled compact resolvent, for the exactly transformed eigenvalues.
No arbitrary Hilbert-index identification or spectral premise is introduced. -/
theorem complexFibreAreaScaleTransportedBasis_mem_originalScaledResolvent
    (i : I) :
    BT i ∈ complexFibreIntegratedResolventEigenspace
      C σ hSmooth L P A1 H
      ((1 + ((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ))⁻¹) := by
  have hshift :
      (1 : ℂ) + ((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ) ≠ 0 :=
    realAreaScale_laplacianShift_ne_zero c hc (ev i)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A H i)
  rw [← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
    C σ hSmooth L P A1 H
    (((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ)) hshift]
  exact complexFibreAreaScaleTransportedBasis_mem_originalScaledLaplacian
    C σ hSmooth L P A H c hc i

end ArithCoh.Archimedean
