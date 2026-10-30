import RequestProject.Deligne.RRNat
import RequestProject.Deligne.DetPairing

/-!
# Line algebra for the additivity of `I c²` (§9 inputs, B5a)

Natural isomorphisms of `Hom`-lines used by `VecBundleIc2`:
* `tH` (`= homTensorInv`): `Hom(A, C) ⊗ Hom(B, D) ≃ Hom(A ⊗ B, C ⊗ D)`, `φ ⊗ ψ ↦ φ ⊗ ψ`;
  `tH_nat`.
* `cancO`: `Hom(X, Y) ≃ Hom(X ⊗ Λ, Y ⊗ Λ)`, `f ↦ f ⊗ Λ`; `cancO_nat`.
* `compL`: `Hom(A, B) ⊗ Hom(B, C) ≃ Hom(A, C)`, `φ ⊗ ψ ↦ ψ ∘ φ` (`compL_tmul`); `compL_nat`.
* `tP`: `Hom(A, B) ⊗ P ≃ Hom(A, B ⊗ P)`, `φ ⊗ p ↦ (a ↦ φ a ⊗ p)`; `tP_nat`.

All natural in every line (naturality as equalities of whole equivalences). General: any
nontrivial commutative ring, invertible modules.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]

section Lines

variable {A B C D A' B' C' D' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C']
  [Module R C'] [AddCommGroup D'] [Module R D']
  [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C]
  [Module.Invertible R D] [Module.Invertible R A'] [Module.Invertible R B']
  [Module.Invertible R C'] [Module.Invertible R D']

/-- `Hom(A, C) ⊗ Hom(B, D) ≃ Hom(A ⊗ B, C ⊗ D)` for lines. -/
abbrev tH (A B C D : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [Module.Invertible R A]
    [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D] :
    (A →ₗ[R] C) ⊗[R] (B →ₗ[R] D) ≃ₗ[R] (A ⊗[R] B →ₗ[R] C ⊗[R] D) :=
  homTensorInv A B C D

lemma tH_tmul (φ : A →ₗ[R] C) (ψ : B →ₗ[R] D) : tH A B C D (φ ⊗ₜ ψ) = TensorProduct.map φ ψ :=
  homTensorLine_tmul _ _ _ _ φ ψ

/-- **Naturality of `tH`.** -/
theorem tH_nat (fA : A ≃ₗ[R] A') (fB : B ≃ₗ[R] B') (fC : C ≃ₗ[R] C') (fD : D ≃ₗ[R] D') :
    (TensorProduct.congr (LinearEquiv.arrowCongr fA fC) (LinearEquiv.arrowCongr fB fD)).trans
        (tH A' B' C' D') =
      (tH A B C D).trans (LinearEquiv.arrowCongr (TensorProduct.congr fA fB)
        (TensorProduct.congr fC fD)) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun φ ψ => ?_)
  refine LinearMap.ext fun x => ?_
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul, tH_tmul,
    LinearEquiv.arrowCongr_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `Hom(X, Y) ≃ Hom(X ⊗ Λ, Y ⊗ Λ)`, `f ↦ f ⊗ Λ`, for a line `Λ`. -/
abbrev cancO (Λ X Y : Type u) [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    (X →ₗ[R] Y) ≃ₗ[R] (X ⊗[R] Λ →ₗ[R] Y ⊗[R] Λ) :=
  Module.Invertible.rTensorEquiv X Y (lineContract Λ)

omit [Module.Invertible R A] [Module.Invertible R B] in
lemma cancO_apply (Λ : Type u) [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    (f : A →ₗ[R] B) : cancO Λ A B f = f.rTensor Λ := rfl

omit [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R A']
  [Module.Invertible R B'] in
/-- **Naturality of `cancO`.** -/
theorem cancO_nat (Λ : Type u) [AddCommGroup Λ] [Module R Λ] [Module.Invertible R Λ]
    (fA : A ≃ₗ[R] A') (fB : B ≃ₗ[R] B') :
    (LinearEquiv.arrowCongr fA fB).trans (cancO Λ A' B') =
      (cancO Λ A B).trans (LinearEquiv.arrowCongr (TensorProduct.congr fA (LinearEquiv.refl R Λ))
        (TensorProduct.congr fB (LinearEquiv.refl R Λ))) := by
  refine LinearEquiv.ext fun f => LinearMap.ext fun x => ?_
  simp only [LinearEquiv.trans_apply, cancO_apply, LinearEquiv.arrowCongr_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Composition of lines** `Hom(A, B) ⊗ Hom(B, C) ≃ Hom(A, C)`. -/
def compL (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Invertible R A] [Module.Invertible R B]
    [Module.Invertible R C] : (A →ₗ[R] B) ⊗[R] (B →ₗ[R] C) ≃ₗ[R] (A →ₗ[R] C) :=
  (tH A B B C).trans ((LinearEquiv.arrowCongr (LinearEquiv.refl R _)
    (TensorProduct.comm R B C)).trans (cancO B A C).symm)

lemma compL_tmul (φ : A →ₗ[R] B) (ψ : B →ₗ[R] C) : compL A B C (φ ⊗ₜ ψ) = ψ ∘ₗ φ := by
  rw [compL, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun x => ?_
  rw [tH_tmul, cancO_apply, LinearEquiv.arrowCongr_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, map_tmul,
      TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
    have := congrArg (TensorProduct.comm R B C) (line_swap_map (R := R) ψ b (φ a))
    simpa using this.symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Naturality of `compL`.** -/
theorem compL_nat (fA : A ≃ₗ[R] A') (fB : B ≃ₗ[R] B') (fC : C ≃ₗ[R] C') :
    (TensorProduct.congr (LinearEquiv.arrowCongr fA fB) (LinearEquiv.arrowCongr fB fC)).trans
        (compL A' B' C') = (compL A B C).trans (LinearEquiv.arrowCongr fA fC) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun φ ψ => ?_)
  refine LinearMap.ext fun x => ?_
  simp [compL_tmul]

/-- `Hom(A, B) ⊗ P ≃ Hom(A, B ⊗ P)`, `φ ⊗ p ↦ (a ↦ φ a ⊗ p)`, for lines. -/
def tP (A B P : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup P] [Module R P] [Module.Invertible R A] [Module.Invertible R B]
    [Module.Invertible R P] : (A →ₗ[R] B) ⊗[R] P ≃ₗ[R] (A →ₗ[R] B ⊗[R] P) :=
  haveI : Module.Invertible R (R →ₗ[R] P) := invertible_hom _ _
  (TensorProduct.congr (LinearEquiv.refl R _) (LinearMap.ringLmapEquivSelf R R P).symm).trans <|
    (tH A R B P).trans (LinearEquiv.arrowCongr (TensorProduct.rid R A) (LinearEquiv.refl R _))

lemma tP_tmul (φ : A →ₗ[R] B) (p : C) (a : A) : tP A B C (φ ⊗ₜ p) a = φ a ⊗ₜ p := by
  simp [tP, tH_tmul]

/-- **Naturality of `tP`.** -/
theorem tP_nat (fA : A ≃ₗ[R] A') (fB : B ≃ₗ[R] B') (fC : C ≃ₗ[R] C') :
    (TensorProduct.congr (LinearEquiv.arrowCongr fA fB) fC).trans (tP A' B' C') =
      (tP A B C).trans (LinearEquiv.arrowCongr fA (TensorProduct.congr fB fC)) := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun φ p => ?_)
  refine LinearMap.ext fun a => ?_
  simp [tP_tmul]

end Lines

end ArithCoh.Deligne.RR
