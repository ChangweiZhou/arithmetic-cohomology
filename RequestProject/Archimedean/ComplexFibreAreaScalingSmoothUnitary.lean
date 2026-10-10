module

public import RequestProject.Archimedean.ComplexFibreAreaScalingEnergy

/-!
# Actual smooth area-scale unitary and Dolbeault intertwining

This is a genuine geometric M2 substep, not an assumed relation between
spectral eigenvalue functions. Rescaling the actual positive smooth area
density A by c>0 multiplies the degree-zero smooth energy norm squared
by c, while keeping degree-one Hilbert pairing independent of A.

The accepted complexFibreLineEnergySectionAreaScaleEquiv is a LINEAR
coefficient-preserving equivalence. This file normalizes it by
(sqrt c)^(-1) to construct a complex-linear ISOMETRIC equivalence of
the original smooth energy domains. The original smooth dbar then
intertwines with the exact factor (sqrt c)^(-1).

The extension of this map to the completed degree-zero Hilbert spaces,
the comparison of domains and adjoints of the unbounded closed dbar,
the actual eigenvalue law lambda_{cA}=lambda_A/c, and the Quillen metric
rescaling are still independent theorem obligations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance smoothAreaUnitaryPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "E0" => ComplexFibreLineEnergySection C σ hSmooth L P A H
local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E1" => ComplexFibreLineEnergySection C σ hSmooth L P A1 H

/-- Norm of the original coefficient-preserving smooth map, computed
directly from the ACTUAL area-density energy identity. -/
theorem complexFibreLineEnergySectionAreaScaleEquiv_norm (f : E0) :
    ‖complexFibreLineEnergySectionAreaScaleEquiv
      C σ hSmooth L P A H c hc f‖ = Real.sqrt c * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hc.le]
  exact complexFibreLineEnergySectionAreaScaleEquiv_norm_sq
    C σ hSmooth L P A H c hc f

/-- Canonical normalized unitary on the original smooth energy domains.
No abstract norm-preservation hypothesis has been inserted. -/
def complexFibreLineEnergySectionAreaScaleUnitary : E0 ≃ₗᵢ[ℂ] E1 where
  toLinearEquiv :=
    (complexFibreLineEnergySectionAreaScaleEquiv
      C σ hSmooth L P A H c hc).trans
      (LinearEquiv.smulOfNeZero ℂ E1 (Real.sqrt c : ℂ)⁻¹
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hc).ne')))
  norm_map' f := by
    change ‖(Real.sqrt c : ℂ)⁻¹ •
      complexFibreLineEnergySectionAreaScaleEquiv C σ hSmooth L P A H c hc f‖ = ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreLineEnergySectionAreaScaleEquiv_norm C σ hSmooth L P A H c hc f,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', one_mul]

/-- Direct evaluation of the normalized equivalence on the actual
smooth section, making scalar transports explicit. -/
theorem complexFibreLineEnergySectionAreaScaleUnitary_apply (f : E0) :
    complexFibreLineEnergySectionAreaScaleUnitary
      C σ hSmooth L P A H c hc f =
        (Real.sqrt c : ℂ)⁻¹ •
          complexFibreLineEnergySectionAreaScaleEquiv
            C σ hSmooth L P A H c hc f := rfl

/-- The ORIGINAL smooth Dolbeault differential is transported with
the exact factor c^(-1/2). The codomain is literally the same degree-one
Hilbert completion because its norm depends on H, not A. -/
theorem complexFibreLineL2SmoothDbar_areaScaleUnitary (f : E0) :
    complexFibreLineL2SmoothDbar C σ hSmooth L P H A1
      (complexFibreLineEnergySectionAreaScaleUnitary
        C σ hSmooth L P A H c hc f) =
      (Real.sqrt c : ℂ)⁻¹ •
        complexFibreLineL2SmoothDbar C σ hSmooth L P H A f := by
  rw [complexFibreLineEnergySectionAreaScaleUnitary_apply]
  rw [map_smul]
  rw [complexFibreLineL2SmoothDbar_areaScale C σ hSmooth L P A H c hc f]

end ArithCoh.Archimedean
