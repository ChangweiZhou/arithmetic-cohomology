module
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Canonical reversal of a perfect pairing through evaluation, with no fresh basis choice. -/
@[expose] public section
noncomputable section
namespace ArithCoh.PNSerre
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Module.IsReflexive R N]
def reversePerfectPairing (e : M ≃ₗ[R] Module.Dual R N) :
    N ≃ₗ[R] Module.Dual R M :=
  (Module.evalEquiv R N).trans e.dualMap
@[simp] theorem reversePerfectPairing_apply (e : M ≃ₗ[R] Module.Dual R N)
    (n : N) (m : M) : reversePerfectPairing e n m = e m n := rfl
end ArithCoh.PNSerre
