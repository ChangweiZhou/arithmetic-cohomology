module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The official flat quotient-kernel equivalence, in the literal
`extendScalars includeRight` category. The only intended receiver is the
actual diagonal slice; no flatness of the specializing algebra is assumed. -/

@[expose] public noncomputable section
open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily

variable {R S Q A : Type} [CommRing R] [CommRing S] [CommRing Q] [CommRing A]
  [Algebra R S] [Algebra R Q] [Algebra S Q] [IsScalarTower R S Q]
  [Algebra R A] [Module.Flat R Q]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Exact categorical form of the official flat quotient-kernel theorem. -/
def flatKernelModuleIso (h : Function.Surjective (algebraMap S Q)) :
    (ModuleCat.extendScalars
      (Algebra.TensorProduct.includeRight : S →ₐ[R] (A ⊗[R] S)).toRingHom).obj
      (ModuleCat.of S (RingHom.ker (algebraMap S Q))) ≅
    ModuleCat.of (A ⊗[R] S)
      (RingHom.ker
        (Algebra.TensorProduct.map (.id A A)
          (IsScalarTower.toAlgHom R S Q)).toRingHom) :=
  (Algebra.kerTensorProductMapIdToAlgHomEquiv R S Q A h).symm.toModuleIso

/-- The original ideal inclusion, on every pure tensor. -/
theorem flatKernelModuleIso_tmul (h : Function.Surjective (algebraMap S Q))
    (c : A) (s : S) (x : RingHom.ker (algebraMap S Q)) :
    ((flatKernelModuleIso (R := R) (A := A) h).hom
      ((c ⊗ₜ[R] s) ⊗ₜ[S,
        (Algebra.TensorProduct.includeRight : S →ₐ[R] (A ⊗[R] S)).toRingHom] x)).1 =
      c ⊗ₜ[R] (s * x.1) := by
  exact Algebra.kerTensorProductMapIdToAlgHomEquiv_symm_apply
    (R := R) (A := A) S Q h c s x

end ArithCoh.Archimedean.ThetaFamily
