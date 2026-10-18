import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u

theorem tensorCancellation_composite_one
    (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    (M V : Type u) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup V] [Module S V] [Module B V] [IsScalarTower S B V]
    (e : B ⊗[A] M ≃ₗ[B] V) (m : M) :
    ((Algebra.IsPushout.cancelBaseChange R S A B M).symm ≪≫ₗ e.restrictScalars S)
      ((1 : S) ⊗ₜ[R] m) = e ((1 : B) ⊗ₜ[A] m) := by
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]

theorem moduleIso_toLinearEquiv_one {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : Type u) [AddCommGroup M] [Module A M]
    (V : Type u) [AddCommGroup V] [Module B V]
    (e : (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of A M) ≅ ModuleCat.of B V)
    (m : M) :
    letI := φ.hom.toAlgebra
    e.toLinearEquiv ((1 : B) ⊗ₜ[A] m) = e.hom ((1 : B) ⊗ₜ[A,φ.hom] m) := rfl

end ArithCoh.Archimedean.H1BaseChange
