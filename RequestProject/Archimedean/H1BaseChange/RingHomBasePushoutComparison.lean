import RequestProject.Archimedean.H1BaseChange.TensorCancellationUnit
noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u
variable {R S : Type u} [CommRing R] [CommRing S] {A B : CommRingCat.{u}}
  (σ : R →+* S) (φ : A ⟶ B)
  [Algebra R A] [Algebra R B] [Algebra S B]
  [hAB : letI := φ.hom.toAlgebra; IsScalarTower R A B]
  [hSB : letI := σ.toAlgebra; IsScalarTower R S B]
  [hP : letI := σ.toAlgebra; letI := φ.hom.toAlgebra
    letI := hAB; letI := hSB; Algebra.IsPushout R S A B]
  (M V : Type u) [AddCommGroup M] [Module A M] [AddCommGroup V] [Module B V]

/-- The original raw base and section carriers with a single chart-ring-hom origin. -/
def ringHomBasePushoutComparison
    (e : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of A M) ≅ ModuleCat.of B V) :
    letI := σ.toAlgebra
    letI : Module R M := Module.compHom M (algebraMap R A)
    letI : Module S V := Module.compHom V (algebraMap S B)
    S ⊗[R] M ≃ₗ[S] V := by
  letI := σ.toAlgebra
  letI := φ.hom.toAlgebra
  letI := hAB
  letI := hSB
  letI := hP
  letI : Module R M := Module.compHom M (algebraMap R A)
  letI : Module S V := Module.compHom V (algebraMap S B)
  letI : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower S B V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e' : B ⊗[A] M ≃ₗ[B] V := e.toLinearEquiv
  exact (Algebra.IsPushout.cancelBaseChange R S A B M).symm ≪≫ₗ e'.restrictScalars S

/-- Tensor cancellation preserves the literal ModuleCat extension unit. -/
theorem ringHomBasePushoutComparison_unit
    (e : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of A M) ≅ ModuleCat.of B V)
    (m : M) :
    letI := σ.toAlgebra
    letI : Module R M := Module.compHom M (algebraMap R A)
    letI : Module S V := Module.compHom V (algebraMap S B)
    ringHomBasePushoutComparison σ φ M V e ((1 : S) ⊗ₜ[R] m) =
      e.hom ((1 : B) ⊗ₜ[A, φ.hom] m) := by
  letI := σ.toAlgebra
  letI : Module R M := Module.compHom M (algebraMap R A)
  letI : Module S V := Module.compHom V (algebraMap S B)
  unfold ringHomBasePushoutComparison
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  rfl

end ArithCoh.Archimedean.H1BaseChange
