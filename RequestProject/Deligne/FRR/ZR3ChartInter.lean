import RequestProject.Deligne.FRR.ZKChartCover

/-! # Row Z15 `hdual` (R3): the charts `V₀ ⊓ V₁` and `Wᵢ` (worker wF1)

Mathlib + A06 + our tree.
* **`frrR3_chartV01_affine`**: `V₀ ⊓ V₁ = X ∩ D₊(ℓ₀ ℓ₁)` is affine (`Proj.basicOpen_mul`, `ℓ₀ ℓ₁` of degree `2`);
* `frrR3_W0_eq`, `frrR3_W1_eq`: `Wᵢ = X_σ ×_{X_K} (X_K ×_X Vᵢ)` (`frrZKChart_U`, `frrZKChart_V`).
-/
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "𝒜" => ArithCoh.Projective.grading (𝓞 K) C.dimension

/-- **`V₀ ⊓ V₁` is affine.** -/
theorem frrR3_chartV01_affine : IsAffineOpen (frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth) := by
  haveI := C.closed
  have h := (Proj.isAffineOpen_basicOpen 𝒜 _
    (SetLike.mul_mem_graded (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose)
      (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose)) (by norm_num)).preimage C.embedding
  rwa [Proj.basicOpen_mul, Scheme.Hom.preimage_inf] at h

theorem frrR3_W0_eq : frrZKW0 C σ hSmooth = complexFibreToGeneric C σ ⁻¹ᵁ (genericFibreι C ⁻¹ᵁ frrZKChartV0 C σ hSmooth) := by
  rw [frrZKW0, frrZKChart_U]

theorem frrR3_W1_eq : frrZKW1 C σ hSmooth = complexFibreToGeneric C σ ⁻¹ᵁ (genericFibreι C ⁻¹ᵁ frrZKChartV1 C σ hSmooth) := by
  rw [frrZKW1, frrZKChart_V]

end ArithCoh.Deligne.FRR
