import RequestProject.Archimedean.AffinePointEvaluationKernel
import RequestProject.Vasiu.FieldSectionPointPrime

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
  have hx : e default ∈ U.1 := by
    rw [← hr]
    exact (r.val default).property
  have hpre : e ⁻¹ᵁ U.1 = ⊤ := by
    apply top_unique
    intro x _
    change e x ∈ U.1
    simpa only [Subsingleton.elim x default] using hx
  rw [toAffineComplexPoint_ker_eq_prime]
  have hprime := VasiuICM.IdentityChart.sectionIdeal_eq_primeIdealOf e U
    ⟨⊤, isAffineOpen_top _⟩ hpre default (by trivial)
  rw [hprime]
  apply congrArg (fun x => (U.2.primeIdealOf x).asIdeal)
  apply Subtype.ext
  exact congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ X => g default) hr

end ArithCoh.Archimedean
