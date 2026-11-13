import RequestProject.Archimedean.CartierPointEvaluationKernel

/-! Attach the actual analytic point-evaluation ideal to the original
geometric section ideal, retaining the literal factorization of the point. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

theorem affinePointEvaluation_ker_eq_sectionIdeal
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (e : Spec (CommRingCat.of ℂ) ⟶ X) [QuasiCompact e]
    (U : X.affineOpens) (r : AffineSchemePoint f U.1)
    (hr : r.val ≫ U.1.ι = e) :
    letI := affineSectionAlgebra f U.1
    RingHom.ker (AffineSchemePoint.toAffineComplexPoint f U.2 r).toAlgHom.toRingHom =
      e.ker.ideal U := by
  letI := affineSectionAlgebra f U.1
  change RingHom.ker (affinePointSectionHom U.2 r.val).hom = e.ker.ideal U
  rw [affinePointSectionHom_ker_eq_originalIdeal, hr]

end ArithCoh.Archimedean
