module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneGram
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Normalize the genuine nonzero degree-one Dolbeault spectrum

For each nonfixed eigenvector `B i` of the actual degree-zero resolvent
with real eigenvalue 0 < mu_i < 1, the actual Laplacian eigenvalue
lambda_i = mu_i^(-1)-1 is strictly positive. The genuine unbounded
differential of `B i` has squared norm lambda_i. Therefore the vectors

  (sqrt lambda_i)^(-1) * dbar (B i)

are an orthonormal family in the *actual* degree-one integrated Hilbert
space; their closure of span is the closed range of the original dbar.
No finite-dimensional harmonic kernel, degree-one heat trace, GAGA,
or Quillen metric is assumed or proved.

DRAFT: source-level proof only; fresh Lean compilation and logical-dependency audits are
required before this theorem may be cited as kernel-checked.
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

local instance positiveOneNormalizationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "raw" => complexFibreIntegratedNonfixedDbarBasisVector C σ hSmooth L P A H

/-- A nonfixed resolvent mode has a strictly positive genuine Laplacian
eigenvalue, not merely a nonnegative one. -/
theorem complexFibreIntegratedNonfixedBasis_laplacian_pos
    (i : {i : I // i.1 ≠ 1}) : 0 < ev i.val := by
  have hV := complexFibreIntegratedResolventHilbertBasis_hasEigenvector
    C σ hSmooth L P A H i.val
  have hreal : (i.val.1.re : ℂ) = i.val.1 :=
    complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H
      (Module.End.hasEigenvalue_of_hasEigenvector hV)
  have hp : 0 < i.val.1.re :=
    complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos
      C σ hSmooth L P A H i.val
  have hle : i.val.1.re ≤ 1 :=
    complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one
      C σ hSmooth L P A H i.val
  have hne : i.val.1.re ≠ 1 := by
    intro hz
    apply i.property
    calc
      i.val.1 = (i.val.1.re : ℂ) := hreal.symm
      _ = 1 := by simp [hz]
  change 0 < i.val.1.re⁻¹ - 1
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact sub_pos.mpr ((one_lt_inv₀ hp).mpr hlt)
  · exact (hne heq).elim

/-- The Gram matrix gives the exact norm squared of each actual unbounded
dbar image, with no assumption on a degree-one spectral basis. -/
theorem complexFibreIntegratedDbarBasis_norm_sq (i : I) :
    ‖complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H i‖ ^ 2 =
      ev i := by
  classical
  let v := complexFibreIntegratedDbarBasisVector C σ hSmooth L P A H i
  have hBi : ⟪B i, B i⟫_ℂ = (1 : ℂ) := by
    simpa only [if_pos rfl] using
      (orthonormal_iff_ite.mp (B).orthonormal) i i
  change ‖v‖ ^ 2 = ev i
  calc
    ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := norm_sq_eq_re_inner
    _ = ((ev i) • (1 : ℂ)).re := by
      simpa only [hBi] using
        congrArg Complex.re
          (complexFibreIntegratedDbarBasis_inner C σ hSmooth L P A H i i)
    _ = ev i := by
      rw [Complex.smul_re]
      simp

/-- Positivity and the exact Gram computation identify the unnormalized
degree-one vector's norm with sqrt of the genuine eigenvalue. -/
theorem complexFibreIntegratedNonfixedDbarBasis_norm
    (i : {i : I // i.1 ≠ 1}) :
    ‖raw i‖ = Real.sqrt (ev i.val) := by
  have hp := complexFibreIntegratedNonfixedBasis_laplacian_pos
    C σ hSmooth L P A H i
  have hsq := complexFibreIntegratedDbarBasis_norm_sq
    C σ hSmooth L P A H i.val
  change ‖raw i‖ ^ 2 = ev i.val at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp.le]
  exact hsq

/-- The normalized nonfixed image in the actual integrated degree-one Hilbert
space, using the real positive Laplacian eigenvalue as normalization. -/
def complexFibreIntegratedNormalizedOneVector (i : {i : I // i.1 ≠ 1}) : F :=
  (Real.sqrt (ev i.val) : ℂ)⁻¹ • raw i

/-- Unit norm for each normalized positive eigenmode. -/
theorem complexFibreIntegratedNormalizedOneVector_norm
    (i : {i : I // i.1 ≠ 1}) :
    ‖complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H i‖ = 1 := by
  have hp := complexFibreIntegratedNonfixedBasis_laplacian_pos
    C σ hSmooth L P A H i
  unfold complexFibreIntegratedNormalizedOneVector
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    complexFibreIntegratedNonfixedDbarBasis_norm C σ hSmooth L P A H i,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne']

/-- Orthogonality of distinct normalized modes follows from the exact
domain-sensitive Gram matrix, not from a supplied positive-degree spectrum. -/
theorem complexFibreIntegratedNormalizedOneVector_inner_zero
    (i j : {i : I // i.1 ≠ 1}) (hij : i ≠ j) :
    ⟪complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H i,
      complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H j⟫_ℂ = 0 := by
  unfold complexFibreIntegratedNormalizedOneVector
  rw [inner_smul_left, inner_smul_right,
    complexFibreIntegratedNonfixedDbarBasis_inner_zero C σ hSmooth L P A H i j hij]
  simp

/-- An actual orthonormal family in the original degree-one integrated Hilbert
space, indexed only by genuine strictly positive eigenmodes. -/
theorem complexFibreIntegratedNormalizedOneVector_orthonormal :
    Orthonormal ℂ (complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H) :=
  ⟨complexFibreIntegratedNormalizedOneVector_norm C σ hSmooth L P A H,
    complexFibreIntegratedNormalizedOneVector_inner_zero C σ hSmooth L P A H⟩

/-- Normalizing each nonzero image by sqrt(lambda_i) does not change its span.
Each scalar is nonzero by the previously proved strict spectral positivity. -/
theorem complexFibreIntegratedNormalizedOneVector_span :
    Submodule.span ℂ (Set.range
      (complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H)) =
    Submodule.span ℂ (Set.range raw) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    unfold complexFibreIntegratedNormalizedOneVector
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hp := complexFibreIntegratedNonfixedBasis_laplacian_pos
      C σ hSmooth L P A H i
    have hc : (Real.sqrt (ev i.val) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    have heq : raw i =
        (Real.sqrt (ev i.val) : ℂ) •
          complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H i := by
      change raw i = (Real.sqrt (ev i.val) : ℂ) •
        (Real.sqrt (ev i.val) : ℂ)⁻¹ • raw i
      exact (smul_inv_smul₀ hc (raw i)).symm
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)

/-- The original degree-one differential range has an explicit orthonormal
family whose span is dense in it. This does not assert a finite-dimensional
orthogonal harmonic complement, a full degree-one heat trace, or GAGA. -/
theorem complexFibreIntegratedNormalizedOneVector_span_closure :
    (Submodule.span ℂ (Set.range
      (complexFibreIntegratedNormalizedOneVector C σ hSmooth L P A H))).topologicalClosure =
        LinearMap.range (D).toLinearMap := by
  rw [complexFibreIntegratedNormalizedOneVector_span]
  exact complexFibreIntegratedNonfixedDbarBasis_span_closure
    C σ hSmooth L P A H

end ArithCoh.Archimedean
