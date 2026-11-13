import RequestProject.Archimedean.ComplexFibrePrincipalGreenChange
import RequestProject.Archimedean.CartierPointKernelEvaluation
import RequestProject.RelativeCanonical.CartierEquationFrameChange
import RequestProject.RelativeCanonical.CartierPointFrameNormChange

/-! A literal Green norm on the original ideal point fibre, independent of the
regular equation on a fixed original principal chart. The scalar coordinate
is the original sheaf pullback coordinate, including at the pole. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance principalCartierNormSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)

/-- The actual affine open underlying the principal chart. -/
def complexFibrePrincipalCartierOpen : (complexFibre C σ).affineOpens :=
  ⟨W, by rw [hW]; exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a⟩

/-- The original scheme-valued point of the inverse principal chart. -/
def complexFibrePrincipalCartierPoint (z : ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ :=
  ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z).val ≫ W.ι

theorem complexFibrePrincipalCartierPoint_range (z : ℂ) :
    Set.range (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z) ⊆ (W : Set _) := by
  rintro _ ⟨x, rfl⟩
  exact (((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z).val x).property

/-- Literal identification of the original point-fibre coefficient with the chart. -/
theorem complexFibrePrincipalCartierPoint_evaluation (z : ℂ)
    (b : ComplexFibreOpenSectionRing C σ W) :
    cartierPointEquationEvaluation (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW)
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)
      (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r z) b =
        complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r z b := by
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
  exact cartierPointEquationEvaluation_eq_sectionEvaluation (complexFibreMap C σ)
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW)
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm z) _ _ rfl b

/-- A genuine pole-ideal equation has its zero at the original chart point. -/
theorem complexFibrePrincipalCartierPoint_equation_zero (ξ : ℂ)
    (t : ComplexFibreOpenSectionRing C σ W)
    (hI : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t}) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r ξ t = 0 := by
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
  exact sectionEvaluation_point_equation_zero (complexFibreMap C σ)
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW)
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm ξ) t hI

/-- The ideal O(-p) uses the reciprocal of the dual Green coefficient. -/
def complexFibrePrincipalCartierFrameNorm
    (I : (complexFibre C σ).IdealSheafData)
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
    (hI : I.ideal (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t})
    (R : ℂ → ℂ) (ξ z : ℂ)
    (v : GeometricComplexPointFibre I.toModules
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)) : ℝ :=
  ‖cartierGeometricPointCoordinates I
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t ht hI
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)
    (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r z) v‖ /
  chartCartierGreenNormCoefficient R
    (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) ξ) z

/-- Changing a regular equation of the original pole ideal leaves the literal
norm on its actual point-pullback fibre unchanged. -/
theorem complexFibrePrincipalCartierFrameNorm_equation_independent
    (ξ : ℂ) (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t₁ t₂ : ComplexFibreOpenSectionRing C σ W)
    (ht₁ : t₁ ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
    (ht₂ : t₂ ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
    (h₁ : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t₁})
    (h₂ : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t₂})
    (R : ℂ → ℂ) (z : ℂ)
    (v : GeometricComplexPointFibre
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)) :
    complexFibrePrincipalCartierFrameNorm C σ hSmooth p W i a hW r _ t₁ ht₁ h₁ R ξ z v =
      complexFibrePrincipalCartierFrameNorm C σ hSmooth p W i a hW r _ t₂ ht₂ h₂ R ξ z v := by
  obtain ⟨u, hu⟩ := regularCartierEquations_unit_change ht₁ (h₁.symm.trans h₂)
  have hz₁ := complexFibrePrincipalCartierPoint_equation_zero C σ hSmooth p W i a hW r ξ t₁ h₁
  have hweight := complexFibrePrincipalGreenNormCoefficient_change C σ hSmooth p W i a hW r
    R ξ hξ t₁ t₂ (u : ComplexFibreOpenSectionRing C σ W) hu hz₁ z
  unfold complexFibrePrincipalCartierFrameNorm
  rw [hweight]
  have h := cartierGeometricPointCoordinates_norm_ratio_change
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) t₁ t₂ ht₁ ht₂ h₁ h₂
    (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r z)
    (complexFibrePrincipalCartierPoint_range C σ hSmooth p W i a hW r z)
    (u : ComplexFibreOpenSectionRing C σ W) hu v
    (chartCartierGreenNormCoefficient R
      (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t₁) ξ) z)
  rw [complexFibrePrincipalCartierPoint_evaluation] at h
  exact h

end ArithCoh.Archimedean
