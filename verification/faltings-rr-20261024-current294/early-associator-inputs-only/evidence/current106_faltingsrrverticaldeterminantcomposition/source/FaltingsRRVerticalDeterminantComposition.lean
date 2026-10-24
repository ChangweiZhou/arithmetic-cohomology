import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only functoriality of the already existing top-exterior map. -/
private theorem fixedHeadTopTransport_trans
    {V W U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (e : V ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] U) :
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (Module.finBasis ℂ V)
  change topExteriorTransport (e.trans f) (topDetVector (Module.finBasis ℂ V)) =
    topExteriorTransport f (topExteriorTransport e (topDetVector (Module.finBasis ℂ V)))
  rw [topExteriorTransport_topDetVector, topExteriorTransport_topDetVector,
    topExteriorTransport_topDetVector]
  congr 1

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.fixedHeadDeterminantEquiv_trans"
  err.flush : IO Unit)


/-- Composition for the actual determinantEquiv, with both cohomology degrees
and the original inverse-dual convention retained. -/
theorem fixedHeadDeterminantEquiv_trans
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L M N : X.Modules} (e : L ≅ M) (f : M ≅ N)
    [FiniteDimensional ℂ (HR φ L 0)] [FiniteDimensional ℂ (HR φ L 1)] :
    determinantEquiv φ (e ≪≫ f) =
      (determinantEquiv φ e).trans (determinantEquiv φ f) := by
  have hc (q : ℕ) : cohomologyEquiv φ (e ≪≫ f) q =
      (cohomologyEquiv φ e q).trans (cohomologyEquiv φ f q) := by
    apply LinearEquiv.toLinearMap_injective
    exact ActualSwapCohomology.map_comp φ e.hom f.hom q
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv, hc 0, hc 1]
  simp only [cohomologyExteriorTransport, fixedHeadTopTransport_trans,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.fixedHeadDeterminantEquiv_trans
