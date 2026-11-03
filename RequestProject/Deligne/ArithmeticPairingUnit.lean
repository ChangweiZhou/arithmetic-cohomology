import RequestProject.Deligne.ArithmeticLambdaIsoCoherence

/-! The original determinant pairing carrier has a constructed unit map,
using the actual sheaf tensor-unit isomorphism, its actual coefficient-induced
lambda transport, and canonical dual evaluation. No unit trivialization is
supplied as a premise. Intrinsic biadditivity/descent remains separate. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual sheaf unit determines the corresponding lambda transport. -/
def arithmeticPairingUnitTensorMap :=
  arithmeticLambdaIsoMap C
    (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN) hN
    (sheafTensorLeftUnitIso N)

/-- The actual unit cross-effect is canonically trivialized by evaluation. -/
def arithmeticPairingUnitLeft :
    arithmeticPairingLine C (SheafOfModules.unit C.X.ringCatSheaf) N
      (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN ≃ₗ[𝓞 K] 𝓞 K :=
  (TensorProduct.congr
    ((TensorProduct.congr (arithmeticPairingUnitTensorMap C N hN)
      (LinearEquiv.refl (𝓞 K) _)).trans
        ((TensorProduct.comm (𝓞 K) _ _).trans
          (Module.Invertible.linearEquiv (𝓞 K) (arithmeticLambdaLine C N hN))))
    (Module.Invertible.linearEquiv (𝓞 K)
      (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf)
        (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X)))).trans (TensorProduct.lid (𝓞 K) (𝓞 K))

/-- Exact evaluation formula in the actual determinant carriers. -/
theorem arithmeticPairingUnitLeft_tmul
    (a : arithmeticLambdaLine C
      (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N)
      (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN))
    (b : Module.Dual (𝓞 K) (arithmeticLambdaLine C N hN))
    (u : Module.Dual (𝓞 K)
      (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf)
        (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X)))
    (v : arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf)
      (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X)) :
    arithmeticPairingUnitLeft C N hN ((a ⊗ₜ[𝓞 K] b) ⊗ₜ[𝓞 K] (u ⊗ₜ[𝓞 K] v)) =
      b (arithmeticPairingUnitTensorMap C N hN a) * u v := rfl

end ArithCoh.Deligne
