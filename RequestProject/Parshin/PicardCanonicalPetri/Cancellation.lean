import RequestProject.Parshin.PicardFittingBridge.SectionQuotient
import Mathlib.LinearAlgebra.TensorProduct.Map
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Parshin.PicardCanonicalPetri
variable {R A L F K : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup L] [Module R L]
  [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

/-- Tensor cancellation of a genuinely supplied map. Geometric determinant
and Deligne identifications must still produce d and phi. -/
def cancelMap (e : L ≃ₗ[R] R) (d : A ⊗[R] L →ₗ[R] F)
    (phi : F ⊗[R] Module.Dual R L ≃ₗ[R] K) : A →ₗ[R] K where
  toFun x := phi (d (x ⊗ₜ[R] e.symm 1) ⊗ₜ[R] e.toLinearMap)
  map_add' := by intros; simp [TensorProduct.add_tmul]
  map_smul' := by intros; simp only [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]

lemma frame_reconstruct (e : L ≃ₗ[R] R) (x : L) :
    x = e x • e.symm 1 := by
  apply e.injective
  simp

/-- Cancelling the same line is independent of its local frame. -/
theorem cancelMap_frame_independent (e f : L ≃ₗ[R] R)
    (d : A ⊗[R] L →ₗ[R] F)
    (phi : F ⊗[R] Module.Dual R L ≃ₗ[R] K) :
    cancelMap e d phi = cancelMap f d phi := by
  have he : e.toLinearMap = e (f.symm 1) • f.toLinearMap := by
    ext x
    change e x = e (f.symm 1) * f x
    rw [frame_reconstruct f x, map_smul]
    simp [mul_comm]
  have hab : f (e.symm 1) * e (f.symm 1) = 1 := by
    have hh := congrArg (fun g : L →ₗ[R] R => g (e.symm 1)) he
    simpa [mul_comm] using hh.symm
  ext x
  simp only [cancelMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [frame_reconstruct f (e.symm 1), he]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, smul_smul]
  rw [mul_comm, hab, one_smul]

/-- Naturality in the actual target line; no isometry is asserted. -/
theorem cancelMap_target (e : L ≃ₗ[R] R) (d : A ⊗[R] L →ₗ[R] F)
    (phi : F ⊗[R] Module.Dual R L ≃ₗ[R] K)
    {K' : Type*} [AddCommGroup K'] [Module R K'] (g : K ≃ₗ[R] K') :
    cancelMap e d (phi.trans g) = g.toLinearMap.comp (cancelMap e d phi) := rfl
end ArithCoh.Parshin.PicardCanonicalPetri
