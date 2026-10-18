import RequestProject.Archimedean.ThetaFamily.OneGraphQuotient
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-!
# The one-graph family fibre and the original cohomological insertion

The quotient factor is the actual point pullback of the pushed diagonal
insertion cokernel. Its canonical geometric specialization is composed with
the previously constructed original Ext-cohomology insertion. H1(E), including
its inverse determinant, is retained. No cohomology vanishing is required.

This verifies the one-graph fibre attachment used by the determinant-family
comparison in roadmap 2D. The r-fold family and theta comparison are further
obligations; neither is asserted here.
-/

noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ)
  (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
  [FiniteDimensional ℂ (pointH C σ E 0)]
  [FiniteDimensional ℂ (pointH C σ E 1)]

local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ

/-- Actual one-graph fibre attachment, with the original H0 and H1 line. -/
def oneGraphPointInsertion :
    (pointLambda C σ (twistDown p.val E) ⊗[ℂ]
      GeometricComplexPointFibre (oneGraphQuotient (complexFibreMap C σ) E) p.val) ≃ₗ[ℂ]
        pointLambda C σ E :=
  (TensorProduct.congr
    (LinearEquiv.refl ℂ (pointLambda C σ (twistDown p.val E)))
    (oneGraphQuotientPointEquiv (complexFibreMap C σ) E hE p.val)).trans
      (complexPointGeometricInsertion C σ p E hE)

/-- The attachment is the original insertion evaluated on the canonical
specialization of the family quotient; no determinant comparison is supplied. -/
theorem oneGraphPointInsertion_tmul
    (x : pointLambda C σ (twistDown p.val E))
    (q : GeometricComplexPointFibre (oneGraphQuotient (complexFibreMap C σ) E) p.val) :
    oneGraphPointInsertion C σ p E hE (x ⊗ₜ[ℂ] q) =
      complexPointGeometricInsertion C σ p E hE
        (x ⊗ₜ[ℂ] oneGraphQuotientPointEquiv (complexFibreMap C σ) E hE p.val q) := by
  simp only [oneGraphPointInsertion, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

end ArithCoh.Archimedean.ThetaFamily
