import RequestProject.Arith.TwoTermQuasiIsoCore
import Mathlib.LinearAlgebra.TensorProduct.Tower

/- Exact original scalar-extension chain map, separated from later harmonic and cone-splitting proofs. Selected for new current validation. -/
noncomputable section
set_option autoImplicit false
open ArithCoh
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
section RingScalarExtension
variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- Base change the two original arrows, retaining their actual chain square. -/
def originalConeScalarExtensionHom (f : TwoTermHom dP dQ) :
    TwoTermHom (dP.baseChange F) (dQ.baseChange F) where
  f0 := f.f0.baseChange F
  f1 := f.f1.baseChange F
  comm := by
    rw [← LinearMap.baseChange_comp, f.comm, LinearMap.baseChange_comp]


end RingScalarExtension
end ArithCoh.Faltings.RiemannRochConstruction
