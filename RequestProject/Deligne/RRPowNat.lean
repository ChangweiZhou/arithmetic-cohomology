import RequestProject.Deligne.RRLinePow

/-!
# Naturality of the tensor-power regroupings (for functoriality of Theorem 9.9)

For isomorphisms `e : M ≃ N` (and `f`, `g`), every regrouping map of `RRLinePow` commutes with
`powCongr`: `powCongr_trans`, `powCongr_refl`, `powZero_nat`, `powOne_nat`, `mulEquiv_nat`,
`cast_nat`, `powSucc_nat`, `powTensor_nat`, `powMul_nat`, `powTwo_nat`, `powDouble_nat`
(and pointwise `_apply`/`_symm` forms). General: any commutative ring, any modules.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  {M N P M' N' : Type u} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

theorem powCongr_trans (n : ℕ) (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P) :
    (powCongr n e).trans (powCongr n e') = powCongr n (e.trans e') := by
  apply LinearEquiv.toLinearMap_injective
  ext a
  simp [powCongr, PiTensorProduct.congr_tprod]

theorem powCongr_refl (n : ℕ) : powCongr n (LinearEquiv.refl R M) = LinearEquiv.refl R _ := by
  apply LinearEquiv.toLinearMap_injective
  ext a
  simp [powCongr, PiTensorProduct.congr_tprod]

theorem powZero_nat (e : M ≃ₗ[R] N) : (powCongr 0 e).trans (powZero N) = powZero M := by
  apply LinearEquiv.toLinearMap_injective
  ext a
  simp [powCongr, powZero, PiTensorProduct.congr_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

theorem powOne_nat (e : M ≃ₗ[R] N) : (powCongr 1 e).trans (powOne N) = (powOne M).trans e := by
  apply LinearEquiv.toLinearMap_injective
  ext a
  simp [powCongr, powOne, PiTensorProduct.congr_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem mulEquiv_nat (a b : ℕ) (e : M ≃ₗ[R] N) :
    (TensorProduct.congr (powCongr a e) (powCongr b e)).trans TensorPower.mulEquiv =
      TensorPower.mulEquiv.trans (powCongr (a + b) e) := by
  apply LinearEquiv.toLinearMap_injective
  ext x y
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, TensorProduct.congr_tmul, powCongr,
    PiTensorProduct.congr_tprod]
  rw [← TensorPower.gMul_def, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
    TensorPower.tprod_mul_tprod, PiTensorProduct.congr_tprod]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem cast_nat {a b : ℕ} (h : a = b) (e : M ≃ₗ[R] N) :
    (powCongr a e).trans (TensorPower.cast R N h) = (TensorPower.cast R M h).trans (powCongr b e) := by
  subst h
  rw [TensorPower.cast_refl, TensorPower.cast_refl]
  rfl

theorem cast_nat_apply {a b : ℕ} (h : a = b) (e : M ≃ₗ[R] N) (x : ⨂[R]^a M) :
    TensorPower.cast R N h (powCongr a e x) = powCongr b e (TensorPower.cast R M h x) := by
  simpa only [LinearEquiv.trans_apply] using LinearEquiv.congr_fun (cast_nat h e) x

theorem powSucc_nat (n : ℕ) (e : M ≃ₗ[R] N) :
    (powCongr (n + 1) e).trans (powSucc N n) =
      (powSucc M n).trans (TensorProduct.congr (powCongr n e) e) := by
  have h := mulEquiv_nat n 1 e
  have h1 := powOne_nat e
  ext x
  simp only [powSucc, LinearEquiv.trans_apply]
  obtain ⟨y, rfl⟩ := (TensorPower.mulEquiv (R := R) (M := M) (n := n) (m := 1)).surjective x
  rw [LinearEquiv.symm_apply_apply, show (powCongr (n + 1) e) (TensorPower.mulEquiv y) =
      TensorPower.mulEquiv (TensorProduct.congr (powCongr n e) (powCongr 1 e) y) from
      (LinearEquiv.congr_fun h y).symm, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    exact congrArg _ (LinearEquiv.congr_fun h1 q)


theorem powZero_nat_apply (e : M ≃ₗ[R] N) (x : ⨂[R]^0 M) : powZero N (powCongr 0 e x) = powZero M x := by
  simpa only [LinearEquiv.trans_apply] using LinearEquiv.congr_fun (powZero_nat e) x

theorem powZero_symm_nat (e : M ≃ₗ[R] N) (r : R) :
    powCongr 0 e ((powZero M).symm r) = (powZero N).symm r := by
  apply (powZero N).injective
  rw [powZero_nat_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem powSucc_nat_apply (n : ℕ) (e : M ≃ₗ[R] N) (x : ⨂[R]^(n + 1) M) :
    powSucc N n (powCongr (n + 1) e x) = TensorProduct.congr (powCongr n e) e (powSucc M n x) := by
  simpa only [LinearEquiv.trans_apply] using LinearEquiv.congr_fun (powSucc_nat n e) x

theorem powSucc_symm_nat (n : ℕ) (e : M ≃ₗ[R] N) (y : ⨂[R]^n M ⊗[R] M) :
    (powSucc N n).symm (TensorProduct.congr (powCongr n e) e y) =
      powCongr (n + 1) e ((powSucc M n).symm y) := by
  apply (powSucc N n).injective
  rw [powSucc_nat_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem powTensorStep_nat (n : ℕ) (f : M ≃ₗ[R] M') (g : N ≃ₗ[R] N') :
    (TensorProduct.congr (powSucc M' n).symm (powSucc N' n).symm).toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm R _ _ M' N').toLinearMap ∘ₗ
          (TensorProduct.congr (TensorProduct.congr (powCongr n f) (powCongr n g))
            (TensorProduct.congr f g)).toLinearMap =
      (TensorProduct.congr (powCongr (n + 1) f) (powCongr (n + 1) g)).toLinearMap ∘ₗ
        (TensorProduct.congr (powSucc M n).symm (powSucc N n).symm).toLinearMap ∘ₗ
          (TensorProduct.tensorTensorTensorComm R _ _ M N).toLinearMap := by
  apply TensorProduct.ext_fourfold'
  intro u v m m'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    TensorProduct.tensorTensorTensorComm_tmul]
  rw [← powSucc_symm_nat, ← powSucc_symm_nat, TensorProduct.congr_tmul, TensorProduct.congr_tmul]

theorem powTensor_nat (n : ℕ) (f : M ≃ₗ[R] M') (g : N ≃ₗ[R] N') (x : ⨂[R]^n (M ⊗[R] N)) :
    powTensor M' N' n (powCongr n (TensorProduct.congr f g) x) =
      TensorProduct.congr (powCongr n f) (powCongr n g) (powTensor M N n x) := by
  induction n with
  | zero =>
    simp only [powTensor, LinearEquiv.trans_apply, powZero_nat_apply, TensorProduct.lid_symm_apply,
      TensorProduct.congr_tmul, powZero_symm_nat]
  | succ n ih =>
    obtain ⟨y, rfl⟩ := (powSucc (M ⊗[R] N) n).symm.surjective x
    simp only [powTensor, LinearEquiv.trans_apply]
    rw [powSucc_nat_apply, LinearEquiv.apply_symm_apply]
    have hy : TensorProduct.congr (powTensor M' N' n) (LinearEquiv.refl R (M' ⊗[R] N'))
        (TensorProduct.congr (powCongr n (TensorProduct.congr f g)) (TensorProduct.congr f g) y) =
        TensorProduct.congr (TensorProduct.congr (powCongr n f) (powCongr n g))
          (TensorProduct.congr f g)
          (TensorProduct.congr (powTensor M N n) (LinearEquiv.refl R (M ⊗[R] N)) y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih]
    rw [hy]
    exact LinearMap.congr_fun (powTensorStep_nat n f g) _

theorem powMul_nat (b a : ℕ) (e : M ≃ₗ[R] N) (x : ⨂[R]^a (⨂[R]^b M)) :
    powMul N b a (powCongr a (powCongr b e) x) = powCongr (a * b) e (powMul M b a x) := by
  induction a with
  | zero =>
    simp only [powMul, LinearEquiv.trans_apply, powZero_nat_apply]
    rw [← cast_nat_apply, powZero_symm_nat]
  | succ a ih =>
    obtain ⟨y, rfl⟩ := (powSucc (⨂[R]^b M) a).symm.surjective x
    simp only [powMul, LinearEquiv.trans_apply]
    rw [powSucc_nat_apply, LinearEquiv.apply_symm_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih]
      rw [← cast_nat_apply]
      congr 1
      have := LinearEquiv.congr_fun (mulEquiv_nat (a * b) b e) (powMul M b a p ⊗ₜ q)
      simpa only [LinearEquiv.trans_apply, TensorProduct.congr_tmul] using this

theorem powTwo_nat (e : M ≃ₗ[R] N) (x : ⨂[R]^2 M) :
    powTwo N (powCongr 2 e x) = TensorProduct.congr e e (powTwo M x) := by
  simp only [powTwo, LinearEquiv.trans_apply, powSucc_nat_apply]
  induction powSucc M 1 x using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul p q =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    congr 1
    simpa only [LinearEquiv.trans_apply] using LinearEquiv.congr_fun (powOne_nat e) p

theorem powDouble_nat (a : ℕ) (e : M ≃ₗ[R] N) (x : ⨂[R]^(a * 2) M) :
    powDouble N a (powCongr (a * 2) e x) = powCongr a (TensorProduct.congr e e) (powDouble M a x) := by
  obtain ⟨y, rfl⟩ := (powMul M 2 a).surjective x
  simp only [powDouble, LinearEquiv.trans_apply]
  rw [← powMul_nat, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, powCongr_trans, powCongr_trans]
  congr 1
  congr 1
  ext z
  exact powTwo_nat e z

end ArithCoh.Deligne.RR
