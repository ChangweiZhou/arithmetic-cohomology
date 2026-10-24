import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! Exact identification of exterior transport with the original cohomology
transport. Degree casts are eliminated by equality induction; no scalar or
coordinate comparison is a hypothesis. -/

noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean.ComplexPointInsertion

@[simp] theorem topExteriorTransport_refl (V : Type*)
    [AddCommGroup V] [Module ℂ V] :
    topExteriorTransport (LinearEquiv.refl ℂ V) =
      LinearEquiv.refl ℂ (TopExterior V) := by
  unfold topExteriorTransport
  rw [exteriorMapEquiv_refl]
  rfl

@[simp] theorem cohomologyExteriorTransport_refl (A0 A1 : Type*)
    [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1] :
    cohomologyExteriorTransport (LinearEquiv.refl ℂ A0) (LinearEquiv.refl ℂ A1) =
      LinearEquiv.refl ℂ (CohomologyLine A0 A1) := by
  simp only [cohomologyExteriorTransport, topExteriorTransport_refl,
    LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]

/-- Changing both target exterior degrees agrees with equality transport of
`detLineMap`. This is equality induction, not a determinant compatibility input. -/
theorem detLineMap_degreeTransport
    {V0 V1 W0 W1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    {n m n' m' : ℕ} (h0 : n = n') (h1 : m = m')
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) :
    TensorProduct.congr
        ((exteriorMapEquiv n e0).trans (exteriorDegreeCongr W0 h0))
        ((exteriorMapEquiv m e1).trans (exteriorDegreeCongr W1 h1)).symm.dualMap =
      (show DetLine n m V0 V1 ≃ₗ[ℂ] DetLine n' m' W0 W1 from by
        rw [← h0, ← h1]
        exact detLineMap e0 e1) := by
  subst n'
  subst m'
  rfl

open AlgebraicGeometry CategoryTheory TopologicalSpace ArithCoh.SheafCoh

/-- The generic five-term transport is the original transport of the actual
HR cohomology spaces, for the given base action and original sheaf isomorphism. -/
theorem cohomologyExteriorTransport_eq_determinantEquiv
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {A B : X.Modules} (s : A ≅ B) :
    cohomologyExteriorTransport (ActualSwapCohomology.cohomologyEquiv φ s 0)
        (ActualSwapCohomology.cohomologyEquiv φ s 1) =
      ActualSwapCohomology.determinantEquiv φ s := by
  exact detLineMap_degreeTransport
    (ActualSwapCohomology.cohomologyEquiv φ s 0).finrank_eq
    (ActualSwapCohomology.cohomologyEquiv φ s 1).finrank_eq
    (ActualSwapCohomology.cohomologyEquiv φ s 0)
    (ActualSwapCohomology.cohomologyEquiv φ s 1)

end ArithCoh.Archimedean.ComplexPointInsertion
