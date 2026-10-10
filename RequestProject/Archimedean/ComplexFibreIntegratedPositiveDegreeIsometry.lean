module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveDegreeComparison

/-! On each positive real eigenspace of the genuine Dolbeault Laplacian,
the original differential has squared norm factor lam. Dividing it by sqrt lam
therefore upgrades the domain-exact degree comparison to a linear isometry.
No degree-one completeness or heat-trace identity is assumed here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedPositiveDegreeIsometryPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "E0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedWeakOneLaplacianEigenspace C σ hSmooth L P A H

/-- The genuine adjoint identity gives the exact differential norm on an eigenspace. -/
theorem complexFibreIntegratedLaplacianEigenspace_dbar_norm_sq
    (lam : ℝ) (x : E0 (lam : ℂ)) (hx : (x : E) ∈ (T).domain) :
    ‖T ⟨x.val, hx⟩‖ ^ 2 = lam * ‖x‖ ^ 2 := by
  obtain ⟨hx', hy, he⟩ :=
    (complexFibreIntegratedWeakLaplacianEigenspace_mem
      C σ hSmooth L P A H (lam : ℂ) x.val).mp x.property
  have hp := LinearPMap.adjoint_isFormalAdjoint
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
    ⟨T ⟨x.val, hx'⟩, hy⟩ ⟨x.val, hx'⟩
  rw [he] at hp
  calc
    ‖T ⟨x.val, hx⟩‖ ^ 2 =
        (⟪T ⟨x.val, hx'⟩, T ⟨x.val, hx'⟩⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (T ⟨x.val, hx'⟩)).symm
    _ = (⟪(lam : ℂ) • (x : E), (x : E)⟫_ℂ).re := congrArg Complex.re hp.symm
    _ = (lam • ⟪(x : E), (x : E)⟫_ℂ).re :=
      congrArg Complex.re (inner_smul_real_left (x : E) (x : E) lam)
    _ = lam * (⟪(x : E), (x : E)⟫_ℂ).re := Complex.smul_re _ _
    _ = lam * ‖x‖ ^ 2 :=
      congrArg (fun r : ℝ => lam * r) (inner_self_eq_norm_sq (𝕜 := ℂ) (x : E))

theorem complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_norm_sq
    (lam : ℝ) (hlam : lam ≠ 0) (x : E0 (lam : ℂ)) :
    ‖complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
      (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam) x‖ ^ 2 = lam * ‖x‖ ^ 2 := by
  obtain ⟨hx, _⟩ :=
    (complexFibreIntegratedWeakLaplacianEigenspace_mem
      C σ hSmooth L P A H (lam : ℂ) x.val).mp x.property
  change ‖(complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
    (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam) x : F)‖ ^ 2 = _
  rw [complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_apply
    C σ hSmooth L P A H (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam) x hx]
  exact complexFibreIntegratedLaplacianEigenspace_dbar_norm_sq C σ hSmooth L P A H lam x hx

theorem complexFibreIntegratedPositiveDegreeEigenspaceEquiv_norm
    (lam : ℝ) (hlam : 0 < lam) (x : E0 (lam : ℂ)) :
    ‖complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
      (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam.ne') x‖ = Real.sqrt lam * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hlam.le]
  exact complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_norm_sq C σ hSmooth L P A H lam hlam.ne' x

/-- The original differential divided by sqrt lam is an isometry between the
two genuine positive eigenspaces. -/
def complexFibreIntegratedPositiveDegreeEigenspaceIsometry
    (lam : ℝ) (hlam : 0 < lam) : E0 (lam : ℂ) ≃ₗᵢ[ℂ] E1 (lam : ℂ) where
  toLinearEquiv :=
    (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
      (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam.ne')).trans
      (LinearEquiv.smulOfNeZero ℂ (E1 (lam : ℂ)) (Real.sqrt lam : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hlam).ne')))
  norm_map' x := by
    change ‖(Real.sqrt lam : ℂ)⁻¹ •
      complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
        (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam.ne') x‖ = ‖x‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreIntegratedPositiveDegreeEigenspaceEquiv_norm C σ hSmooth L P A H lam hlam,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hlam).ne', one_mul]

theorem complexFibreIntegratedPositiveDegreeEigenspaceIsometry_apply
    (lam : ℝ) (hlam : 0 < lam) (x : E0 (lam : ℂ)) (hx : (x : E) ∈ (T).domain) :
    (complexFibreIntegratedPositiveDegreeEigenspaceIsometry C σ hSmooth L P A H lam hlam x : F) =
      (Real.sqrt lam : ℂ)⁻¹ • T ⟨x.val, hx⟩ := by
  change (Real.sqrt lam : ℂ)⁻¹ •
    (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H
      (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam.ne') x : F) = _
  rw [complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_apply
    C σ hSmooth L P A H (lam : ℂ) (Complex.ofReal_ne_zero.mpr hlam.ne') x hx]

end ArithCoh.Archimedean
