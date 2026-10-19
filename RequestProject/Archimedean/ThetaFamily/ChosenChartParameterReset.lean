import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSlice
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalModuleFrame

/-! The actual parameter-reset morphism fixes the original curve coordinate
and replaces the second point by the specified chosen-chart point. This is
the pullback map for the fixed divisor factor in O(q-q0). -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
local notation "R" => TensorRing C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local instance resetSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

/-- The original first-factor inclusion after the literal point slice. -/
def parameterResetRing (a : ℂ) : R →ₐ[ℂ] R :=
  Algebra.TensorProduct.includeLeft.comp (diagonalSlice C σ hSmooth p a)

/-- The genuine affine scheme morphism, not a map on chosen coordinates. -/
def parameterReset (a : ℂ) : X ⟶ X :=
  Spec.map (CommRingCat.ofHom (parameterResetRing C σ hSmooth p a).toRingHom)

theorem evaluationTensor_parameterReset (a : ℂ) (w : ℂ × ℂ) :
    (evaluationTensor C σ hSmooth p w).comp (parameterResetRing C σ hSmooth p a) =
      evaluationTensor C σ hSmooth p (w.1, a) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro s t
  change evaluationTensor C σ hSmooth p w
      ((s * algebraMap ℂ A (evaluation C σ hSmooth p a t)) ⊗ₜ[ℂ] (1 : A)) =
    evaluation C σ hSmooth p w.1 s * evaluation C σ hSmooth p a t
  simp only [evaluationTensor_tmul, map_mul, map_one, mul_one,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Actual product points transform by the literal parameter reset. -/
theorem productPoint_parameterReset (a : ℂ) (w : ℂ × ℂ) :
    productPoint C σ hSmooth p w ≫ parameterReset C σ hSmooth p a =
      productPoint C σ hSmooth p (w.1, a) := by
  rw [productPoint, parameterReset, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((evaluationTensor C σ hSmooth p w).comp
        (parameterResetRing C σ hSmooth p a)).toRingHom) = _
  rw [evaluationTensor_parameterReset]
  rfl

/-- The common inner domain for both actual divisor factors contains the
same uniform product disk whenever its reset point does. -/
theorem productDisk_mem_frame_and_reset (a : Γ(X, ⊤))
    (v : Γ(X, (X).basicOpen a)) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈ (X).basicOpen v) :
    ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈
        (X).basicOpen v ⊓ parameterReset C σ hSmooth p 0 ⁻¹ᵁ (X).basicOpen v := by
  intro w hw
  refine ⟨hmem w hw, ?_⟩
  change parameterReset C σ hSmooth p 0
    (productPoint C σ hSmooth p w default) ∈ (X).basicOpen v
  rw [← Scheme.Hom.comp_apply, productPoint_parameterReset]
  exact hmem (w.1, 0) ⟨hw.1, mem_ball_self hr⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
