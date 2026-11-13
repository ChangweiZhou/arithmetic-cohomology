import Mathlib.RingTheory.Smooth.Kaehler

/-! # Conormal differentials of a split augmentation

For a `B`-algebra augmentation `σ : C →ₐ[B] B`, its kernel `I` has a
canonical comparison `I/I² ≃ₗ[B] B ⊗[C] Ω[C⁄B]`. The `C`-action on the
left tensor factor is induced by `σ`; the `B`-action on `I/I²` is the
restriction of its `C`-action along the given structure map `B → C`.

Injectivity follows from the structural section `B → C/I²`. Surjectivity
is the conormal exact sequence and `Ω[B⁄B] = 0`. No smoothness or freeness
assumption is needed. This algebraic comparison does not assert a global
choice of sections or a Riemann–Roch result.
-/

noncomputable section

open scoped TensorProduct

namespace VasiuICM

universe u v

variable {B : Type u} {C : Type v} [CommRing B] [CommRing C]
  [Algebra B C] (σ : C →ₐ[B] B)

/-- The canonical map on the augmentation conormal module, with scalars
restricted from `C` to the given coefficient ring `B`. -/
def splitAugmentationConormalMap :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    (RingHom.ker σ.toRingHom).Cotangent →ₗ[B] B ⊗[C] Ω[C⁄B] := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  letI : IsScalarTower B C B := IsScalarTower.of_algHom σ
  exact (KaehlerDifferential.kerCotangentToTensor B C B).restrictScalars B

@[simp]
theorem splitAugmentationConormalMap_toCotangent
    (x : RingHom.ker σ.toRingHom) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    splitAugmentationConormalMap σ ((RingHom.ker σ.toRingHom).toCotangent x) =
      (1 : B) ⊗ₜ[C] KaehlerDifferential.D B C x.1 := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  rfl

/-- A split augmentation makes the conormal comparison bijective. The
splitting here is already part of being a `B`-algebra map to `B`. -/
theorem splitAugmentationConormalMap_bijective :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    Function.Bijective (splitAugmentationConormalMap σ) := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  letI : IsScalarTower B C B := IsScalarTower.of_algHom σ
  have hsurj : Function.Surjective (algebraMap C B) := by
    intro b
    refine ⟨algebraMap B C b, ?_⟩
    exact σ.commutes b
  constructor
  · let Q := C ⧸ (RingHom.ker (algebraMap C B)) ^ 2
    let sectionMap : B →ₐ[B] Q := Algebra.ofId B Q
    have hsection :
        (IsScalarTower.toAlgHom B C B).kerSquareLift.comp sectionMap = AlgHom.id B B := by
      exact AlgHom.ext fun b => (IsScalarTower.toAlgHom B C B).kerSquareLift.commutes b
    let retraction :=
      (retractionKerCotangentToTensorEquivSection (R := B) (P := C) (S := B) hsurj).symm
        ⟨sectionMap, hsection⟩
    have hleft : Function.LeftInverse retraction.1 (splitAugmentationConormalMap σ) := by
      intro x
      exact LinearMap.congr_fun retraction.2 x
    exact hleft.injective
  · letI : Subsingleton Ω[B⁄B] :=
      KaehlerDifferential.subsingleton_of_surjective B B
        (show Function.Surjective (algebraMap B B) from fun b => ⟨b, rfl⟩)
    intro y
    exact (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
      B C B hsurj y).mp (Subsingleton.elim _ _)

/-- The canonical `B`-linear equivalence `I/I² ≃ B ⊗[C] Ω[C⁄B]` for
`I = ker σ`, where `B` is a `C`-algebra through the augmentation `σ`. -/
def splitAugmentationConormalEquiv :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    (RingHom.ker σ.toRingHom).Cotangent ≃ₗ[B] B ⊗[C] Ω[C⁄B] := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  exact LinearEquiv.ofBijective (splitAugmentationConormalMap σ)
    (splitAugmentationConormalMap_bijective σ)

/-- The comparison sends the conormal class of `x ∈ ker σ` to `1 ⊗ dx`. -/
@[simp]
theorem splitAugmentationConormalEquiv_toCotangent
    (x : RingHom.ker σ.toRingHom) :
    letI : Algebra C B := σ.toRingHom.toAlgebra
    splitAugmentationConormalEquiv σ ((RingHom.ker σ.toRingHom).toCotangent x) =
      (1 : B) ⊗ₜ[C] KaehlerDifferential.D B C x.1 := by
  letI : Algebra C B := σ.toRingHom.toAlgebra
  rfl

end VasiuICM

#print axioms VasiuICM.splitAugmentationConormalMap_bijective
#print axioms VasiuICM.splitAugmentationConormalEquiv
#print axioms VasiuICM.splitAugmentationConormalEquiv_toCotangent
