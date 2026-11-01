import RequestProject.Archimedean.ComplexFibreOriginalFirstJetExactKernel
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original order-two point quotient, not a free jet surrogate

The ORIGINAL affine structure-sheaf section ring on the actual smooth
complex fibre has a first jet J_p=(evaluation, original Kahler derivative).
Both its SURJECTIVITY and exact kernel m_p^2 have been obtained from the
original Cartier equation with nonzero derivative.

Mathlib's FIRST ISOMORPHISM THEOREM then constructs an actual linear
equivalence
       Γ(W,O) / ker(J_p)  ≃_ℂ  ℂ × ℂ.
The kernel is proved to be the literal square of the original point
ideal, rather than an imposed infinitesimal quotient model. Thus the
original doubled-point quotient has ℂ-dimension 2.

This is the exact finite-dimensional local quotient needed for the
COINCIDENT-point filtration determinant. The global sheaf quotient,
comparison with the arithmetic lambda line, and the residue metric on
this jet quotient have not yet been constructed. Source only;
no compilation, new branch, or workflow.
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
  (z : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalJetQuotientSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Actual order-two jet quotient of the ORIGINAL local section ring.
The denominator is the kernel of the TRUE evaluation+Kaehler derivative
map; the following theorem identifies it with the original m_p². -/
noncomputable def complexFibreOriginalFirstJetQuotientEquiv
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    (ComplexFibreOpenSectionRing C σ W ⧸
      (complexFibrePrincipalOriginalFirstJet
        C σ hSmooth p W i a hW r z hz).ker) ≃ₗ[ℂ] ℂ × ℂ :=
  (complexFibrePrincipalOriginalFirstJet
    C σ hSmooth p W i a hW r z hz).quotKerEquivOfSurjective
      (complexFibrePrincipalOriginalFirstJet_surjective_of_cartier
        C σ hSmooth p W i a hW r z hz t hker)

/-- The quotient denominator is exactly the square of the actual
evaluation ideal, viewed on the underlying original section set. -/
theorem complexFibreOriginalFirstJet_kernel_is_pointIdealSquare
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    ((complexFibrePrincipalOriginalFirstJet
      C σ hSmooth p W i a hW r z hz).ker :
        Set (ComplexFibreOpenSectionRing C σ W)) =
      ((RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
          C σ hSmooth p W i a hW r z).toRingHom) ^ 2 :
        Set (ComplexFibreOpenSectionRing C σ W)) := by
  ext s
  change
    complexFibrePrincipalOriginalFirstJet C σ hSmooth p W i a hW r z hz s =
      (0, 0) ↔
      s ∈ (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom) ^ 2
  exact complexFibrePrincipalOriginalFirstJet_kernel_iff_pointIdealSq
    C σ hSmooth p W i a hW r z hz t s hker

/-- The ORIGINAL doubled-point quotient is two-dimensional over
the complex fibre field. This is derived from the actual quotient
equivalence, not assumed as a length-two geometric hypothesis. -/
theorem complexFibreOriginalFirstJet_quotient_finrank_two
    (t : ComplexFibreOpenSectionRing C σ W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    Module.finrank ℂ
      (ComplexFibreOpenSectionRing C σ W ⧸
        (complexFibrePrincipalOriginalFirstJet
          C σ hSmooth p W i a hW r z hz).ker) = 2 := by
  exact (complexFibreOriginalFirstJetQuotientEquiv
    C σ hSmooth p W i a hW r z hz t hker).finrank_eq.trans (by simp)

end ArithCoh.Archimedean
