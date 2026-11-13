import RequestProject.Archimedean.H1BaseChange.RingHomBasePushoutComparison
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

/-- Compose map substitution and the affine unit equality at the common raw-carrier origin. -/
theorem ringHomBasePushoutComparison_unit_of_eq
    (e : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of A M) ≅ ModuleCat.of B V) :
    letI := σ.toAlgebra
    letI : Module R M := Module.compHom M (algebraMap R A)
    letI : Module S V := Module.compHom V (algebraMap S B)
    ∀ (k : S ⊗[R] M ≃ₗ[S] V), k = ringHomBasePushoutComparison σ φ M V e →
      ∀ (m : M) (v : V), e.hom ((1 : B) ⊗ₜ[A, φ.hom] m) = v →
        k ((1 : S) ⊗ₜ[R] m) = v := by
  letI := σ.toAlgebra
  letI : Module R M := Module.compHom M (algebraMap R A)
  letI : Module S V := Module.compHom V (algebraMap S B)
  intro k h m v hv
  exact (congrArg (fun l : S ⊗[R] M ≃ₗ[S] V => l ((1 : S) ⊗ₜ[R] m)) h).trans
    ((ringHomBasePushoutComparison_unit σ φ M V e m).trans hv)

end ArithCoh.Archimedean.H1BaseChange
