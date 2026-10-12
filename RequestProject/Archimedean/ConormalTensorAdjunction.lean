import RequestProject.Archimedean.ConormalWedgeBasisChange
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Tensoring the literal determinant quotient isomorphism with the dual
conormal determinant gives adjunction. The resulting map is independent
of the conormal basis, because the two actual determinants cancel. -/

noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean
variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n : ℕ}

 def dualTopExteriorBasisCoordinate (b : Module.Basis (Fin n) R N) :
    Module.Dual R (ExteriorAlgebra.exteriorPower R n N) ≃ₗ[R] R :=
  (topExteriorBasisCoordinate b).symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)

 theorem dualTopExteriorBasisCoordinate_apply (b : Module.Basis (Fin n) R N)
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N)) :
    dualTopExteriorBasisCoordinate b φ = φ (exteriorPower.ιMulti R n b) := by
  change φ ((topExteriorBasisCoordinate b).symm 1) = _
  rw [topExteriorBasisCoordinate_symm_one]

variable (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)
  (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)
  (q : Module.Basis (Fin 1) R Q) (e : M ≃ₗ[R] N × Q)
  (hf : ∀ x, e (f x) = (x, 0)) (he : ∀ x, g x = (e x).2)

 def conormalTensorAdjunction :
    (Module.Dual R (ExteriorAlgebra.exteriorPower R n N) ⊗[R]
      ExteriorAlgebra.exteriorPower R (n + 1) M) ≃ₗ[R] Q :=
  (TensorProduct.congr (dualTopExteriorBasisCoordinate b)
    (conormalWedgeEquiv f b g hExact hg q e hf he).symm).trans (TensorProduct.lid R Q)

 theorem conormalTensorAdjunction_tmul
    (φ : Module.Dual R (ExteriorAlgebra.exteriorPower R n N))
    (w : ExteriorAlgebra.exteriorPower R (n + 1) M) :
    conormalTensorAdjunction f b g hExact hg q e hf he (φ ⊗ₜ[R] w) =
      φ (exteriorPower.ιMulti R n b) •
        (conormalWedgeEquiv f b g hExact hg q e hf he).symm w := by
  simp only [conormalTensorAdjunction, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, dualTopExteriorBasisCoordinate_apply]

 theorem conormalTensorAdjunction_basis_independent
    (b' : Module.Basis (Fin n) R N) :
    (conormalTensorAdjunction f b' g hExact hg q e hf he).toLinearMap =
      (conormalTensorAdjunction f b g hExact hg q e hf he).toLinearMap := by
  apply TensorProduct.ext'
  intro φ w
  simp only [LinearEquiv.coe_coe, conormalTensorAdjunction_tmul]
  let E := conormalWedgeEquiv f b g hExact hg q e hf he
  let E' := conormalWedgeEquiv f b' g hExact hg q e hf he
  have hinv : b.det b' • E'.symm w = E.symm w := by
    apply E.injective
    rw [map_smul, E.apply_symm_apply]
    have h := LinearMap.congr_fun
      (conormalWedgeDescent_basisChange f b b' g hExact hg) (E'.symm w)
    change E' (E'.symm w) = b.det b' • E (E'.symm w) at h
    rw [E'.apply_symm_apply] at h
    exact h.symm
  rw [topExterior_basis_expansion b b', map_smul]
  change (b.det b' * φ (exteriorPower.ιMulti R n b)) • E'.symm w =
    φ (exteriorPower.ιMulti R n b) • E.symm w
  rw [mul_comm, ← smul_smul, hinv]

end ArithCoh.Archimedean
