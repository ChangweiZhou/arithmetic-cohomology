import RequestProject.Deligne.BaseChangeHom
import RequestProject.Deligne.VecBundleIc2

/-!
# Base change of the line algebra of `I c²` (§9 inputs, F4a)

Compatibility (C's `BC.Compat α β μ μ'`: `μ' (α a) = β (μ a)`) of the canonical isomorphisms of
`VecBundleIc2Lines` with base change along `R → S`, on C's base-change maps `homMap`,
`tensorMap`, `powMap`:
* `compat_refl`, `compat_trans`, `compat_symm`;
* `compat_arrowCongr`, `compat_congr`, `compat_comm`;
* `compat_tH`, `compat_cancO`, `compat_compL`, `compat_tP`;
* `compat_mulEquiv` (`TensorPower.mulEquiv`).

General: any commutative rings, invertible lines (any modules where `Hom` is not involved).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.BC

open ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

section General

variable {A B C A' B' C' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']
  [AddCommGroup C'] [Module R C'] [Module S C'] [IsScalarTower R S C']
  {αA : A →ₗ[R] A'} {αB : B →ₗ[R] B'} {αC : C →ₗ[R] C'}

omit [Algebra R S] [IsScalarTower R S A'] in
lemma compat_refl : Compat αA αA (LinearEquiv.refl R A) (LinearEquiv.refl S A') := fun _ => rfl

omit [Algebra R S] [IsScalarTower R S A'] [IsScalarTower R S B'] [IsScalarTower R S C'] in
lemma compat_trans {μ : A ≃ₗ[R] B} {ν : B ≃ₗ[R] C} {μS : A' ≃ₗ[S] B'} {νS : B' ≃ₗ[S] C'}
    (h1 : Compat αA αB μ μS) (h2 : Compat αB αC ν νS) :
    Compat αA αC (μ.trans ν) (μS.trans νS) := fun a => by
  rw [LinearEquiv.trans_apply, h1, h2]; rfl

omit [Algebra R S] [IsScalarTower R S A'] [IsScalarTower R S B'] in
lemma compat_symm {μ : A ≃ₗ[R] B} {μS : A' ≃ₗ[S] B'} (h : Compat αA αB μ μS) :
    Compat αB αA μ.symm μS.symm := fun b => by
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

lemma compat_comm : Compat (tensorMap (S := S) αA αB) (tensorMap (S := S) αB αA)
    (TensorProduct.comm R A B) (TensorProduct.comm S A' B') := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {A₂ B₂ A₂' B₂' : Type u} [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
  [AddCommGroup A₂'] [Module R A₂'] [Module S A₂'] [IsScalarTower R S A₂']
  [AddCommGroup B₂'] [Module R B₂'] [Module S B₂'] [IsScalarTower R S B₂']
  {αA₂ : A₂ →ₗ[R] A₂'} {αB₂ : B₂ →ₗ[R] B₂'}

lemma compat_congr {f : A ≃ₗ[R] A₂} {fS : A' ≃ₗ[S] A₂'} {g : B ≃ₗ[R] B₂} {gS : B' ≃ₗ[S] B₂'}
    (hf : Compat αA αA₂ f fS) (hg : Compat αB αB₂ g gS) :
    Compat (tensorMap (S := S) αA αB) (tensorMap (S := S) αA₂ αB₂) (TensorProduct.congr f g)
      (TensorProduct.congr fS gS) := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hf a, hg b]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **`arrowCongr` is compatible with base change** (`homMap` on both sides). -/
lemma compat_arrowCongr (hA : IsBaseChange S αA) (hA₂ : IsBaseChange S αA₂)
    {f : A ≃ₗ[R] A₂} {fS : A' ≃ₗ[S] A₂'} {g : B ≃ₗ[R] B₂} {gS : B' ≃ₗ[S] B₂'}
    (hf : Compat αA αA₂ f fS) (hg : Compat αB αB₂ g gS) :
    Compat (homMap hA αB) (homMap hA₂ αB₂) (LinearEquiv.arrowCongr f g)
      (LinearEquiv.arrowCongr fS gS) := fun φ =>
  hA₂.algHom_ext _ _ fun a => by
    rw [LinearEquiv.arrowCongr_apply, compat_symm hf a, homMap_apply, hg, homMap_apply,
      LinearEquiv.arrowCongr_apply]

end General

section Lines

variable {A B C D A' B' C' D' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
  [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B']
  [AddCommGroup C'] [Module R C'] [Module S C'] [IsScalarTower R S C']
  [AddCommGroup D'] [Module R D'] [Module S D'] [IsScalarTower R S D']
  [Module.Invertible S A'] [Module.Invertible S B'] [Module.Invertible S C']
  [Module.Invertible S D']
  {αA : A →ₗ[R] A'} {αB : B →ₗ[R] B'} {αC : C →ₗ[R] C'} {αD : D →ₗ[R] D'}

/-- **`tH` is compatible with base change.** -/
lemma compat_tH (hA : IsBaseChange S αA) (hB : IsBaseChange S αB) :
    Compat (tensorMap (S := S) (homMap hA αC) (homMap hB αD))
      (homMap (tensorMap_isBaseChange hA hB) (tensorMap (S := S) αC αD))
      (tH A B C D) (tH A' B' C' D') := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul φ ψ =>
    rw [tensorMap_tmul, tH_tmul, tH_tmul]
    refine (tensorMap_isBaseChange hA hB).algHom_ext _ _ fun y => ?_
    rw [homMap_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp

omit [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible S A']
  [Module.Invertible S B'] in
/-- **`cancO` is compatible with base change.** -/
lemma compat_cancO (hC : IsBaseChange S αC) (hA : IsBaseChange S αA) :
    Compat (homMap hA αB) (homMap (tensorMap_isBaseChange hA hC) (tensorMap (S := S) αB αC))
      (cancO C A B) (cancO C' A' B') := fun f =>
  (tensorMap_isBaseChange hA hC).algHom_ext _ _ fun y => by
    rw [homMap_apply, cancO_apply, cancO_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a c => simp

omit [Module.Invertible R D] [Module.Invertible S D'] in
/-- **`compL` is compatible with base change.** -/
lemma compat_compL (hA : IsBaseChange S αA) (hB : IsBaseChange S αB) :
    Compat (tensorMap (S := S) (homMap hA αB) (homMap hB αC)) (homMap hA αC)
      (compL A B C) (compL A' B' C') := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul φ ψ =>
    rw [tensorMap_tmul, compL_tmul, compL_tmul]
    exact hA.algHom_ext _ _ fun a => by
      rw [LinearMap.comp_apply, homMap_apply, homMap_apply, homMap_apply, LinearMap.comp_apply]

omit [Module.Invertible R D] [Module.Invertible S D'] in
/-- **`tP` is compatible with base change.** -/
lemma compat_tP (hA : IsBaseChange S αA) :
    Compat (tensorMap (S := S) (homMap hA αB) αC) (homMap hA (tensorMap (S := S) αB αC))
      (tP A B C) (tP A' B' C') := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul φ p =>
    rw [tensorMap_tmul]
    exact hA.algHom_ext _ _ fun a => by
      rw [tP_tmul, homMap_apply, homMap_apply, tP_tmul, tensorMap_tmul]

end Lines

section Pow

variable {A A' : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A'] {α : A →ₗ[R] A'}

/-- **`TensorPower.mulEquiv` is compatible with base change.** -/
lemma compat_mulEquiv (m n : ℕ) :
    Compat (tensorMap (S := S) (powMap (S := S) α m) (powMap (S := S) α n))
      (powMap (S := S) α (m + n)) (TensorPower.mulEquiv (R := R) (M := A))
      (TensorPower.mulEquiv (R := S) (M := A')) := by
  have key : ((TensorPower.mulEquiv (R := S) (M := A')).toLinearMap.restrictScalars R) ∘ₗ
      tensorMap (S := S) (powMap (S := S) α m) (powMap (S := S) α n) =
      powMap (S := S) α (m + n) ∘ₗ (TensorPower.mulEquiv (R := R) (M := A)).toLinearMap := by
    refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun f =>
      PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)))
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, tensorMap_tmul,
      powMap_tprod]
    rw [← TensorPower.gMul_def, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
      TensorPower.tprod_mul_tprod, powMap_tprod]
    congr 1
    refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  exact fun x => LinearMap.congr_fun key x

end Pow

end ArithCoh.Deligne.BC
