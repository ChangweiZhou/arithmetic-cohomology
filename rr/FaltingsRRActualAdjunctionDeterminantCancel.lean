import FaltingsRRActualAdjunctionDeterminant
import Mathlib.RingTheory.PicardGroup

/-! SOURCE ONLY, NOT COMPILED. Exact cancellation of the ACTUAL original
integral adjunction composite. This uses mathlib's existing tensor
cancellation equivalence, not a basis or a Picard-class representative.
Only the two quotient DETERMINANT lines are paired here. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

local notation "R" => 𝓞 K
local notation "L" => originalAdjunctionIdealLambda C E
local notation "B" => ↥((originalAdjunctionScalarQuotientDet C E hO : (Submodule (𝓞 K) K)ˣ) :
  Submodule (𝓞 K) K)
local notation "W" => ↥((originalAdjunctionDualQuotientDet C E : (Submodule (𝓞 K) K)ˣ) :
  Submodule (𝓞 K) K)

/-- Reorder only tensor factors of the actual stabilized original map. -/
def originalAdjunctionIntegralRightStabilized :
    ((B ⊗[R] W) ⊗[R] L) ≃ₗ[R] (R ⊗[R] L) :=
  (TensorProduct.comm R (B ⊗[R] W) L).trans
  ((TensorProduct.assoc R L B W).symm.trans
  ((originalAdjunctionIntegralStabilized C E hO).trans
    (TensorProduct.lid R L).symm))

/-- Existing faithful tensor cancellation, with the original ordinary dual
and its canonical evaluation. It does not choose a generator of L. -/
private def originalAdjunctionCancelEquiv :
    ((B ⊗[R] W) →ₗ[R] R) ≃ₗ[R]
      (((B ⊗[R] W) ⊗[R] L) →ₗ[R] (R ⊗[R] L)) :=
  Module.Invertible.rTensorEquiv (B ⊗[R] W) R
    ((TensorProduct.comm R L (Module.Dual R L)).trans
      (Module.Invertible.linearEquiv R L))

/-- The integral determinant pairing forced by the four original arrows. -/
def originalAdjunctionIntegralPairingLinear : (B ⊗[R] W) →ₗ[R] R :=
  (originalAdjunctionCancelEquiv C E hO).symm
    (originalAdjunctionIntegralRightStabilized C E hO).toLinearMap

/-- Tensoring this pairing back is LITERALLY the original map, not merely
an equality of Picard classes or of generic ranks. -/
theorem originalAdjunctionIntegralPairingLinear_rTensor :
    (originalAdjunctionIntegralPairingLinear C E hO).rTensor L =
      (originalAdjunctionIntegralRightStabilized C E hO).toLinearMap :=
  (originalAdjunctionCancelEquiv C E hO).apply_symm_apply _

/-- Bijectivity is inherited from the original integral composite by
existing faithful tensor cancellation. No finite-support duality is used. -/
theorem originalAdjunctionIntegralPairingLinear_bijective :
    Function.Bijective (originalAdjunctionIntegralPairingLinear C E hO) := by
  have h := (congrArg (fun g : ((B ⊗[R] W) ⊗[R] L) →ₗ[R] (R ⊗[R] L) => Function.Bijective ⇑g)
    (originalAdjunctionIntegralPairingLinear_rTensor C E hO)).mpr
      (originalAdjunctionIntegralRightStabilized C E hO).bijective
  exact (Module.Invertible.rTensor_bijective_iff («R» := 𝓞 K) (M := L)).mp h

def originalAdjunctionIntegralPairing : (B ⊗[R] W) ≃ₗ[R] R :=
  LinearEquiv.ofBijective (originalAdjunctionIntegralPairingLinear C E hO)
    (originalAdjunctionIntegralPairingLinear_bijective C E hO)

/-- The actual integral equivalence required by horizontal adjunction.
This is det(W) -> dual(det(B)), NOT W -> dual(B). -/
def originalAdjunctionIntegralDetDual : W ≃ₗ[R] Module.Dual R B :=
  Module.Invertible.linearEquivDual
    ((TensorProduct.comm R W B).trans (originalAdjunctionIntegralPairing C E hO))

/-- Its evaluation is exactly the cancelled original pairing. -/
theorem originalAdjunctionIntegralDetDual_apply (w : W) (b : B) :
    originalAdjunctionIntegralDetDual C E hO w b =
      originalAdjunctionIntegralPairing C E hO (b ⊗ₜ[R] w) := by
  unfold originalAdjunctionIntegralDetDual
  rw [Module.Invertible.linearEquivDual, LinearEquiv.ofBijective_apply,
    TensorProduct.curry_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.comm_tmul]

set_option maxHeartbeats 2000000 in
/-- Recover the original stabilized map from this actual pairing. -/
theorem originalAdjunctionIntegralPairing_stabilized
    (x : L) (b : B) (w : W) :
    originalAdjunctionIntegralStabilized C E hO ((x ⊗ₜ[R] b) ⊗ₜ[R] w) =
      originalAdjunctionIntegralPairing C E hO (b ⊗ₜ[R] w) • x := by
  have h := LinearMap.congr_fun (originalAdjunctionIntegralPairingLinear_rTensor C E hO)
    ((b ⊗ₜ[R] w) ⊗ₜ[R] x)
  simp only [LinearMap.rTensor_tmul, LinearEquiv.coe_coe] at h
  unfold originalAdjunctionIntegralRightStabilized at h
  simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.assoc_symm_tmul] at h
  have h2 := congrArg (TensorProduct.lid R L) h
  simp only [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul] at h2
  exact h2.symm

end ArithCoh.Faltings.RiemannRochConstruction
