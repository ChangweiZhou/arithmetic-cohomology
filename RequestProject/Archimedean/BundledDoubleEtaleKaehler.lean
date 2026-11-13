import RequestProject.Archimedean.ComplexFibreNormalizedNestedAdjunction
import RequestProject.Archimedean.IteratedEtaleKaehler

/-! Canonical étale comparison at the bundled ring origin, before specializing
its rings to concrete localizations. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
namespace ArithCoh.Archimedean.BundledDoubleEtaleKaehler
variable {A S T : CommRingCat} (f : A ⟶ S) (g : S ⟶ T)
variable [Algebra ℂ A] [Algebra ℂ S] [Algebra ℂ T]

/-- Both scalar actions are the ones belonging to the original maps. -/
def bundledDoubleEtaleKaehlerEquiv :
    letI : Algebra A S := f.hom.toAlgebra
    letI : Algebra S T := g.hom.toAlgebra
    ∀ [IsScalarTower ℂ A S] [IsScalarTower ℂ S T]
      [Algebra.FormallyEtale A S] [Algebra.FormallyEtale S T],
    (ModuleCat.extendScalars g.hom).obj
      ((ModuleCat.extendScalars f.hom).obj (ModuleCat.of A (KaehlerDifferential ℂ A))) ≃ₗ[T]
      KaehlerDifferential ℂ T := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  intro _ _ _ _
  exact (doubleExtendCarrierEquiv f g (ModuleCat.of A (KaehlerDifferential ℂ A))).trans
    (iteratedEtaleKaehlerEquiv ℂ A S T)

/-- Normalization on every original differential. -/
theorem bundledDoubleEtaleKaehlerEquiv_D :
    letI : Algebra A S := f.hom.toAlgebra
    letI : Algebra S T := g.hom.toAlgebra
    ∀ [IsScalarTower ℂ A S] [IsScalarTower ℂ S T]
      [Algebra.FormallyEtale A S] [Algebra.FormallyEtale S T] (a : A),
    bundledDoubleEtaleKaehlerEquiv f g
      ((doubleExtendCarrierEquiv f g (ModuleCat.of A (KaehlerDifferential ℂ A))).symm
        (1 ⊗ₜ[S] (1 ⊗ₜ[A] KaehlerDifferential.D ℂ A a))) =
      KaehlerDifferential.D ℂ T (g.hom (f.hom a)) := by
  letI : Algebra A S := f.hom.toAlgebra
  letI : Algebra S T := g.hom.toAlgebra
  intro _ _ _ _ a
  simp only [bundledDoubleEtaleKaehlerEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact iteratedEtaleKaehlerEquiv_D ℂ A S T a
end ArithCoh.Archimedean.BundledDoubleEtaleKaehler
