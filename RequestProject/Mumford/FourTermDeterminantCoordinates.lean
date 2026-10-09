module

public import RequestProject.Mumford.SurfaceAcyclicConeDeterminant
public import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! The determinant of the actual even-to-odd splitting of a four-term exact complex. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FourTermDeterminantCoordinates
open SerreLambda DRR.InsertionMaps

section Parity
variable {K A B Z C D : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup Z] [Module K Z] [AddCommGroup C] [Module K C]
  [AddCommGroup D] [Module K D]

/-- First split the final row, then the first row; the auxiliary cycles are retained inside the map. -/
def parityEquiv (e0 : (A × Z) ≃ₗ[K] B) (e1 : (Z × D) ≃ₗ[K] C) :
    (A × C) ≃ₗ[K] B × D :=
  ((LinearEquiv.refl K A).prodCongr e1.symm).trans
    ((LinearEquiv.prodAssoc K A Z D).symm.trans
      (e0.prodCongr (LinearEquiv.refl K D)))

@[simp] theorem parityEquiv_apply (e0 : (A × Z) ≃ₗ[K] B) (e1 : (Z × D) ≃ₗ[K] C)
    (x : A × C) : parityEquiv e0 e1 x = (e0 (x.1,(e1.symm x.2).1),(e1.symm x.2).2) := rfl

/-- The cycle-basis determinant cancels between the two genuine row splittings. -/
theorem parityEquiv_determinant {na nb nz nc nd : ℕ}
    (a : Module.Basis (Fin na) K A) (b : Module.Basis (Fin nb) K B)
    (z : Module.Basis (Fin nz) K Z) (c : Module.Basis (Fin nc) K C)
    (d : Module.Basis (Fin nd) K D) (h0 : na + nz = nb) (h1 : nz + nd = nc)
    (e0 : (A × Z) ≃ₗ[K] B) (e1 : (Z × D) ≃ₗ[K] C) :
    determinantScalar ((finProdBasis a c).reindex
      (finCongr (show na + nc = nb + nd by omega))) (finProdBasis b d) (parityEquiv e0 e1) =
      determinantScalar ((finProdBasis a z).reindex (finCongr h0)) b e0 *
        (determinantScalar ((finProdBasis z d).reindex (finCongr h1)) c e1)⁻¹ := by
  let hA : na + nc = na + (nz + nd) := congrArg (na + ·) h1.symm
  let hB : na + (nz + nd) = (na + nz) + nd := (Nat.add_assoc na nz nd).symm
  let hC : (na + nz) + nd = nb + nd := congrArg (· + nd) h0
  change determinantScalar ((finProdBasis a c).reindex (finCongr (hA.trans (hB.trans hC))))
    (finProdBasis b d) (parityEquiv e0 e1) = _
  rw [parityEquiv,
    determinantScalar_fin_trans (finProdBasis a c) (finProdBasis a (finProdBasis z d))
      (finProdBasis b d) hA (hB.trans hC),
    determinantScalar_fin_trans (finProdBasis a (finProdBasis z d))
      (finProdBasis (finProdBasis a z) d) (finProdBasis b d) hB hC,
    determinantScalar_fin_prod (finProdBasis a z) d b d h0 rfl e0 (LinearEquiv.refl K D),
    determinantScalar_fin_assoc_symm a z d,
    determinantScalar_fin_prod a c a (finProdBasis z d) rfl h1.symm (LinearEquiv.refl K A) e1.symm]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_refl, mul_one, one_mul]
  rw [eq_inv_of_mul_eq_one_left (determinantScalar_fin_symm_mul (finProdBasis z d) c h1 e1)]

end Parity

section Integral
variable {R A B Z C D : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup Z] [Module R Z] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  (E0 : ExactRow R A B Z) (E1 : ExactRow R Z C D)

/-- The genuine integral even-to-odd splitting is built from the original two exact rows. -/
def integralParityEquiv (s0 : E0.Section) (s1 : E1.Section) : (A × C) ≃ₗ[R] B × D :=
  ((LinearEquiv.refl R A).prodCongr (E1.split s1).symm).trans
    ((LinearEquiv.prodAssoc R A Z D).symm.trans
      ((E0.split s0).prodCongr (LinearEquiv.refl R D)))

@[simp] theorem integralParityEquiv_apply (s0 : E0.Section) (s1 : E1.Section) (x : A × C) :
    integralParityEquiv E0 E1 s0 s1 x =
      (E0.i x.1 + s0.1 ((E1.split s1).symm x.2).1,E1.q x.2) := by
  change ((E0.split s0) (x.1,((E1.split s1).symm x.2).1),
    ((E1.split s1).symm x.2).2) = _
  rw [ExactRow.split_apply, ExactRow.split_symm_snd]

variable {K : Type*} [Field K] [Algebra R K]

/-- The inverse of the genuine base-changed row splitting on an actual pure tensor. -/
theorem genericRowSplit_symm_tmul (e : (Z × D) ≃ₗ[R] C) (k : K) (c : C) :
    (genericRowSplit (K := K) e).symm (k ⊗ₜ[R] c) =
      (k ⊗ₜ[R] (e.symm c).1,k ⊗ₜ[R] (e.symm c).2) := by
  apply (genericRowSplit (K := K) e).injective
  rw [LinearEquiv.apply_symm_apply, genericRowSplit_tmul]
  simp only [Prod.mk.eta, LinearEquiv.apply_symm_apply]

/-- The integral parity equivalence base changes to the actual generic row splittings. -/
theorem genericParityEquiv (s0 : E0.Section) (s1 : E1.Section) :
    genericProdEquiv (K := K) (integralParityEquiv E0 E1 s0 s1) =
      parityEquiv (genericRowSplit (K := K) (E0.split s0))
        (genericRowSplit (K := K) (E1.split s1)) := by
  have ht (k : K) (a : A) (c : C) :
      genericProdEquiv (K := K) (integralParityEquiv E0 E1 s0 s1)
        (k ⊗ₜ[R] a,k ⊗ₜ[R] c) =
      parityEquiv (genericRowSplit (K := K) (E0.split s0))
        (genericRowSplit (K := K) (E1.split s1)) (k ⊗ₜ[R] a,k ⊗ₜ[R] c) := by
    rw [genericProdEquiv_tmul, parityEquiv_apply, genericRowSplit_symm_tmul,
      genericRowSplit_tmul]
    rfl
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    simpa only [TensorProduct.tmul_zero] using ht k a 0
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa only [TensorProduct.tmul_zero] using ht k 0 c

/-- The determinant of the original integral parity map is the two actual row-scalar ratio. -/
theorem integralParityEquiv_determinant
    (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
    (z : IntegralDeterminantData R K Z) (c : IntegralDeterminantData R K C)
    (d : IntegralDeterminantData R K D) (s0 : E0.Section) (s1 : E1.Section) :
    determinantScalar ((finProdBasis a.basis c.basis).reindex (finCongr
      (show a.rank + c.rank = b.rank + d.rank by
        have h0 := rowRankEquality a b z E0 s0
        have h1 := rowRankEquality z c d E1 s1
        omega)))
      (finProdBasis b.basis d.basis)
      (genericProdEquiv (K := K) (integralParityEquiv E0 E1 s0 s1)) =
        rowScalar a b z E0 s0 * (rowScalar z c d E1 s1)⁻¹ := by
  rw [genericParityEquiv]
  exact parityEquiv_determinant a.basis b.basis z.basis c.basis d.basis
    (rowRankEquality a b z E0 s0) (rowRankEquality z c d E1 s1)
    (genericRowSplit (K := K) (E0.split s0)) (genericRowSplit (K := K) (E1.split s1))

end Integral
end ArithCoh.Mumford.FourTermDeterminantCoordinates
