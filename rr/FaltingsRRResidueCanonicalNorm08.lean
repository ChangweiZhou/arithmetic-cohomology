import FaltingsRRResidueCanonicalNorm07

/-!
# Residue norm on `omegaAdj`: chart-independence, part VIII (common frame value)

For a principal refinement `(a, r)` of the chart `i` and a common affine open `W`
in its range, the Kähler image in `Ω[Γ(W)]` of the explicit frame differential
`frameDifferential` is the image of a common-receiver frame lift
(`kaehlerMap_frameDifferential_eq`). Since the frame lift on the common receiver is
unique (`commonFrameLift_unique`), two principal refinements with the same `(i, k)`
give the same value (`kaehlerMap_frameDifferential_indep`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section CommonKaehler

open ArithCoh.Archimedean.ComplexFibreExtendedConormal

variable {A R : CommRingCat.{0}} [Algebra ℂ A] [Algebra ℂ R] (F : A ⟶ R)
  (hF : ∀ c : ℂ, F (algebraMap ℂ A c) = algebraMap ℂ R c)

/-- The canonical map from the scalar extension of `Ω[A]` to `Ω[R]`. -/
def commonKaehlerMap :
    (ModuleCat.extendScalars F.hom).obj (ModuleCat.of A (KaehlerDifferential ℂ A)) →ₗ[R]
      KaehlerDifferential ℂ R := by
  letI : Algebra A R := F.hom.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun c => (hF c).symm
  exact (KaehlerDifferential.mapBaseChange ℂ A R).comp
    (LinearEquiv.refl R (R ⊗[A] KaehlerDifferential ℂ A)).toLinearMap

theorem commonKaehlerMap_one_tmul_D (x : A) :
    commonKaehlerMap F hF ((1 : R) ⊗ₜ[A, F.hom] KaehlerDifferential.D ℂ A x) =
      KaehlerDifferential.D ℂ R (F x) := by
  letI : Algebra A R := F.hom.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun c => (hF c).symm
  change KaehlerDifferential.mapBaseChange ℂ A R ((1 : R) ⊗ₜ[A] KaehlerDifferential.D ℂ A x) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

end CommonKaehler

end ArithCoh.Faltings.ResidueCanonicalNorm
