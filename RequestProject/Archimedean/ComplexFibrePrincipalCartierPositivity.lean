import RequestProject.Archimedean.ComplexFibrePrincipalCartierNorm
import RequestProject.Archimedean.CartierPointEvaluationKernel
import RequestProject.Archimedean.ComplexFibreCartierEquationSimpleZero

/-! Positive original ideal-fibre norm at the pole. The actual point kernel
and original coordinate derivation produce nonvanishing; it is not assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance principalCartierPositiveSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)


/-- The evaluation kernel is the actual original point ideal on this chart. -/
theorem complexFibrePrincipalCartierPoint_kernel (ξ : ℂ) :
    RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r ξ).toRingHom =
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
        (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) :=
  affinePointSectionHom_ker_eq_originalIdeal (complexFibreMap C σ)
    (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW)
    ((complexFibrePrincipalChart C σ hSmooth p W i a hW r).symm ξ)

/-- Original regular equations have a positive literal Green coefficient at
its pole; the nonzero derivative is derived from the actual point ideal. -/
theorem complexFibrePrincipalCartierNormCoefficient_pos
    (ξ : ℂ) (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t : ComplexFibreOpenSectionRing C σ W)
    (hI : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t})
    (R : ℂ → ℂ) :
    0 < chartCartierGreenNormCoefficient R
      (dslope (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r w t) ξ) ξ := by
  apply chartCartierGreenNormCoefficient_pos
  rw [dslope_same]
  exact complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal C σ hSmooth p W i a hW r ξ hξ t
    ((complexFibrePrincipalCartierPoint_kernel C σ hSmooth p W i a hW r ξ).trans hI)

/-- Positive definiteness on the actual pole-ideal pullback fibre. -/
theorem complexFibrePrincipalCartierPoleNorm_eq_zero_iff
    (ξ : ℂ) (hξ : ξ ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W))
    (hI : (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.ideal
      (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) = Ideal.span {t})
    (R : ℂ → ℂ)
    (v : GeometricComplexPointFibre
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ).ker.toModules
      (complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r ξ)) :
    complexFibrePrincipalCartierFrameNorm C σ hSmooth p W i a hW r _ t ht hI R ξ ξ v = 0 ↔ v = 0 := by
  have hpos := complexFibrePrincipalCartierNormCoefficient_pos C σ hSmooth p W i a hW r ξ hξ t hI R
  unfold complexFibrePrincipalCartierFrameNorm
  rw [div_eq_zero_iff]
  simp only [ne_of_gt hpos, or_false, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

end ArithCoh.Archimedean
