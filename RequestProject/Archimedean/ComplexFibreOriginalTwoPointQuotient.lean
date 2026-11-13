import RequestProject.Archimedean.ComplexFibreOriginalTwoPointEvaluation
import RequestProject.Archimedean.ComplexFibreOriginalFirstJetQuotient
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original two-point quotient for DISTINCT complex geometric points

The original section-ring interpolation theorem supplies the actual
surjective evaluation map Γ(W,O) → ℂ×ℂ. Its kernel is the PRODUCT
of the two original maximal point ideals, by the already proved
geometric comaximality, not an abstract imposed quotient.

Hence the canonical quotient by the actual two-point evaluation
kernel is two-dimensional. Together with the already constructed
coincident-point kernel m_p² and first-jet quotient, this gives both
local branches of the length-two geometric insertion problem.

The next map-level task is to compare the TWO quotient determinant
trivializations as the points coalesce, then insert this into the
original sheaf-cohomology filtration squares.

Uncompiled source as requested.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hzw : z ≠ w)

local instance originalTwoPointQuotientAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- This equivalence has the ACTUAL original section ring quotient as
its source and the pair of ACTUAL original point evaluations as its map. -/
noncomputable def complexFibreOriginalTwoPointQuotientEquiv :
    (ComplexFibreOpenSectionRing C σ W ⧸
      (complexFibrePrincipalOriginalTwoPointEvaluation
        C σ hSmooth p W i a hW r z w).ker) ≃ₗ[ℂ] ℂ × ℂ :=
  (complexFibrePrincipalOriginalTwoPointEvaluation
    C σ hSmooth p W i a hW r z w).quotKerEquivOfSurjective
      (complexFibrePrincipalOriginalTwoPointEvaluation_surjective
        C σ hSmooth p W i a hW r z w hz hw hzw)

include hz hw hzw in
/-- The submodule quotient denominator is the PRODUCT of the original
geometric point ideals, viewed as a subset of the original ring. -/
theorem complexFibreOriginalTwoPointQuotient_kernel_product :
    ((complexFibrePrincipalOriginalTwoPointEvaluation
      C σ hSmooth p W i a hW r z w).ker :
        Set (ComplexFibreOpenSectionRing C σ W)) =
      ((RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) *
       (RingHom.ker
        (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r w).toRingHom) :
        Set (ComplexFibreOpenSectionRing C σ W)) := by
  ext s
  change complexFibrePrincipalOriginalTwoPointEvaluation
    C σ hSmooth p W i a hW r z w s = (0,0) ↔ _
  exact complexFibrePrincipalOriginalTwoPointEvaluation_zero_iff_product
    C σ hSmooth p W i a hW r z w hz hw hzw s

include hz hw hzw in
/-- The quotient of the original affine section module by the product
of distinct point ideals has complex dimension EXACTLY two. -/
theorem complexFibreOriginalTwoPointQuotient_finrank_two :
    Module.finrank ℂ
      (ComplexFibreOpenSectionRing C σ W ⧸
        (complexFibrePrincipalOriginalTwoPointEvaluation
          C σ hSmooth p W i a hW r z w).ker) = 2 := by
  exact (complexFibreOriginalTwoPointQuotientEquiv
    C σ hSmooth p W i a hW r z w hz hw hzw).finrank_eq.trans (by simp)

end ArithCoh.Archimedean
