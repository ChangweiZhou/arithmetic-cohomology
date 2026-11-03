import RequestProject.Parshin.PicardCanonicalPetri.LocalCokernel
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Parshin.PicardCanonicalPetri
variable {R A L F : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
  [AddCommGroup F] [Module R F]

/-- The actual dual-line coordinate equivalence. -/
def dualFrame (e : L ≃ₗ[R] R) : Module.Dual R L ≃ₗ[R] R where
  toFun h := h (e.symm 1)
  invFun c := c • e.toLinearMap
  left_inv h := by
    ext x
    change h (e.symm 1) * e x = h x
    rw [frame_reconstruct e x, map_smul]
    simp [mul_comm]
  right_inv c := by simp
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- Coordinates on the actual tensor line. -/
def productFrame (a : A ≃ₗ[R] R) (e : L ≃ₗ[R] R) : A ⊗[R] L ≃ₗ[R] R :=
  (TensorProduct.congr a e).trans (TensorProduct.lid R R)

/-- Local determinant-to-pairing comparison, constructed on the tensor module.
Its identification with the geometric Deligne comparison is not supplied here. -/
def pairingFrame (f : F ≃ₗ[R] R) (e : L ≃ₗ[R] R) :
    F ⊗[R] Module.Dual R L ≃ₗ[R] R :=
  (TensorProduct.congr f (dualFrame e)).trans (TensorProduct.lid R R)

/-- The local determinant map uses the Petri coefficient s^2. -/
def chartDeterminant (a : A ≃ₗ[R] R) (e : L ≃ₗ[R] R)
    (f : F ≃ₗ[R] R) (s : R) : A ⊗[R] L →ₗ[R] F :=
  localLineMap (productFrame a e) f (s^2)

/-- Cancellation actually produces the same s^2 coefficient on the chart. -/
theorem chart_cancel_coefficient (a : A ≃ₗ[R] R) (e : L ≃ₗ[R] R)
    (f : F ≃ₗ[R] R) (s : R) (x : A) :
    cancelMap e (chartDeterminant a e f s) (pairingFrame f e) x = s^2 * a x := by
  simp [cancelMap, chartDeterminant, localLineMap,
    ArithCoh.Parshin.PicardFittingBridge.sectionEmbedding,
    productFrame, pairingFrame, dualFrame]

/-- The same constructed map can be cancelled in any other frame. -/
theorem chart_cancel_any_frame (a : A ≃ₗ[R] R) (e e' : L ≃ₗ[R] R)
    (f : F ≃ₗ[R] R) (s : R) (x : A) :
    cancelMap e' (chartDeterminant a e f s) (pairingFrame f e) x = s^2 * a x := by
  rw [cancelMap_frame_independent e' e]
  exact chart_cancel_coefficient a e f s x

/-- Local cokernel length is produced from the tensor cancellation map itself. -/
theorem chart_cancel_length (a : A ≃ₗ[R] R) (e : L ≃ₗ[R] R)
    (f : F ≃ₗ[R] R) (s : R) (hs : s ∈ nonZeroDivisors R) :
    Module.length R (R ⧸ LinearMap.range
      (cancelMap e (chartDeterminant a e f s) (pairingFrame f e))) =
      2 * Ring.ord R s := by
  apply petriLine_length a (LinearEquiv.refl R R) _ 1 s hs
  intro x
  simpa using chart_cancel_coefficient a e f s x
end ArithCoh.Parshin.PicardCanonicalPetri
