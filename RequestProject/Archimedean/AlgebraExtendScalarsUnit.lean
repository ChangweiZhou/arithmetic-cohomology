import RequestProject.Archimedean.ExtensionAffineConormalUnit

/-! The categorical scalar-extension unit has its literal tensor value
under the comparison for the original algebra action. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem algebraExtendScalarsTensorIso_unit (M : ModuleCat R) (m : M) :
    (algebraExtendScalarsTensorIso (A := A) M).hom
      ((1 : A) ⊗ₜ[R,algebraMap R A] m) = (1 : A) ⊗ₜ[R] m := by
  let β : Algebra R A := inferInstance
  have hu (α : Algebra R A) (hα : α = β) :
      letI : Algebra R A := β
      (show (letI : Algebra R A := α; ModuleCat.of A (A ⊗[R] M)) ≅
          ModuleCat.of A (A ⊗[R] M) from by rw [hα]).hom
        (letI : Algebra R A := α; (1 : A) ⊗ₜ[R] m) =
      (1 : A) ⊗ₜ[R] m := by
    subst α
    rfl
  exact hu (algebraMap R A).toAlgebra (toAlgebra_algebraMap (R := R) (S := A))

end ArithCoh.Archimedean
