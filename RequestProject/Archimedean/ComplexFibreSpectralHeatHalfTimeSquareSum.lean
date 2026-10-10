module

public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeat

/-! The half-time basis-square sum is exactly the spectral heat multiplier
sum. This translates actual square summability into convergence of the
spectral diagonal sum, without a heat/kernel or spatial trace identity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance spectralHalfTimeSquarePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H

theorem complexFibreIntegratedHeatReal_apply_basis {t : ℝ} (ht : 0 ≤ t) (i : I) :
    Heat t (B i) = (Real.exp (-t * eigenvalue i) : ℂ) • B i := by
  apply (B).repr.injective
  apply lp.ext
  funext j
  rw [complexFibreIntegratedHeatReal_repr C σ hSmooth L P A H ht, map_smul]
  change (Real.exp (-t * eigenvalue j) : ℂ) * (B).repr (B i) j =
    (Real.exp (-t * eigenvalue i) : ℂ) * (B).repr (B i) j
  by_cases hij : i = j
  · subst j
    rfl
  · have hzero : (B).repr (B i) j = 0 := by
      rw [(B).repr_apply_apply]
      exact (B).orthonormal.inner_eq_zero (Ne.symm hij)
    rw [hzero,mul_zero,mul_zero]

theorem complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
    {t : ℝ} (ht : 0 ≤ t) (i : I) :
    ‖Heat (t/2) (B i)‖^2 = Real.exp (-t * eigenvalue i) := by
  rw [complexFibreIntegratedHeatReal_apply_basis C σ hSmooth L P A H
    (div_nonneg ht (by norm_num)), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), (B).orthonormal.norm_eq_one, mul_one, pow_two,
    ← Real.exp_add]
  congr 1
  ring

theorem complexFibreIntegratedHeatReal_spectral_sum_of_halfTime_square_sum
    {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (fun i : I => ‖Heat (t/2) (B i)‖^2)) :
    Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      HasSum (fun i : I => Real.exp (-t * eigenvalue i))
        (∑' i : I, ‖Heat (t/2) (B i)‖^2) := by
  constructor
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      C σ hSmooth L P A H ht] using hs
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      C σ hSmooth L P A H ht] using hs.hasSum

end ArithCoh.Archimedean
