module

public import RequestProject.Archimedean.ComplexFibreAreaScalingLaplacianEigenReverse

/-!
# Actual geometric area-scaling equivalence of unbounded eigenspaces

The original degree-zero closed Dolbeault operator and its adjoint have
already been identified under genuine constant rescaling of the area form.
The preceding proofs provide both directions on the *literal* operator
domains, yielding a genuine linear equivalence of the eigenspace submodules.
No condition about matching independently indexed resolvent Hilbert bases
is postulated here. The resulting finrank equality is an actual
multiplicity statement, not an enumeration of their labels.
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

local instance areaScaleEigenEquivPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "L0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "L1" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A1 H

/-- Positive geometric scaling is nonzero in the actual complex coefficient field. -/
theorem complexFibreAreaScaleCoeff_ne_zero (c : ℝ) (hc : 0 < c) :
    (c : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt hc)

/-- This is purely scalar arithmetic, not an assumed spectral scaling law. -/
theorem complexFibreAreaScaleEigScalar_cancel (c : ℝ) (hc : 0 < c) (lam : ℂ) :
    (c : ℂ) * (((c : ℂ)⁻¹) * lam) = lam := by
  calc
    (c : ℂ) * (((c : ℂ)⁻¹) * lam) =
        (((c : ℂ) * (c : ℂ)⁻¹) * lam) := by rw [mul_assoc]
    _ = lam := by
      rw [mul_inv_cancel₀ (complexFibreAreaScaleCoeff_ne_zero c hc), one_mul]

/-- Literal eigenspace equivalence of the two original unbounded
Dolbeault Laplacians under cA, including *both* graph domains. -/
def complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv (lam : ℂ) :
    L0 lam ≃ₗ[ℂ] L1 (((c : ℂ)⁻¹) * lam) where
  toFun := fun x =>
    ⟨U (x : E0), complexFibreIntegratedWeakLaplacianEigen_areaScale_forward
      C σ hSmooth L P A H c hc lam x.val x.property⟩
  invFun := fun y =>
    ⟨(U).symm (y : E1), by
      have hrev := complexFibreIntegratedWeakLaplacianEigen_areaScale_reverse
        C σ hSmooth L P A H c hc (((c : ℂ)⁻¹) * lam) y.val y.property
      simpa only [complexFibreAreaScaleEigScalar_cancel c hc lam] using hrev⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact (U).symm_apply_apply (x : E0)
  right_inv := by
    intro y
    apply Subtype.ext
    exact (U).apply_symm_apply (y : E1)
  map_add' := by
    intro x y
    apply Subtype.ext
    exact (U).map_add (x : E0) (y : E0)
  map_smul' := by
    intro a x
    apply Subtype.ext
    exact (U).map_smul a (x : E0)

/-- The equivalence is exactly the original Hilbert unitary, not an
unrelated linear bijection between spaces of the same dimension. -/
theorem complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv_apply
    (lam : ℂ) (x : L0 lam) :
    ((complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv
      C σ hSmooth L P A H c hc lam x : L1 (((c : ℂ)⁻¹) * lam)) : E1) =
        U (x : E0) := rfl

/-- Preservation of the actual Hilbert norm on every original eigenvector. -/
theorem complexFibreIntegratedWeakLaplacianEigenspace_areaScale_norm
    (lam : ℂ) (x : L0 lam) :
    ‖complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv
       C σ hSmooth L P A H c hc lam x‖ = ‖x‖ := by
  change
    ‖((complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv
      C σ hSmooth L P A H c hc lam x :
      L1 (((c : ℂ)⁻¹) * lam)) : E1)‖ = ‖(x : E0)‖
  rw [complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv_apply]
  exact (U).norm_map (x : E0)

/-- Exact equality of multiplicities for the two genuine operator
eigenspaces, obtained by the constructed geometric equivalence. -/
theorem complexFibreIntegratedWeakLaplacianEigenspace_areaScale_finrank
    (lam : ℂ) :
    Module.finrank ℂ (L0 lam) =
      Module.finrank ℂ (L1 (((c : ℂ)⁻¹) * lam)) :=
  (complexFibreIntegratedWeakLaplacianEigenspace_areaScale_equiv
    C σ hSmooth L P A H c hc lam).finrank_eq

end ArithCoh.Archimedean
