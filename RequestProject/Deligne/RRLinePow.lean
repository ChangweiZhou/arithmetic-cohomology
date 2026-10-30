import RequestProject.Deligne.Var2Lines
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Tensor powers of lines without bases (§9 assembly layer)

Over any commutative ring `R`, for arbitrary modules (invertible where stated):
`powZero`, `powOne`, `powSucc`, `powTwo`, `powCongr`, `powTensor`
(`(M ⊗ N)^{⊗n} ≃ M^{⊗n} ⊗ N^{⊗n}`), `powMul` (`(M^{⊗b})^{⊗a} ≃ M^{⊗ab}`), `powSwap`,
`powDouble`, the instance `pow_invertible`; and the line maps `evalEquiv`
(`X ⊗ Hom(X,Y) ≃ Y`), `endEquiv` (`End X ≃ R`), `moveRight` (`X ⊗ Y ≃ Z ⇒ X ≃ Z ⊗ Y^∨`), `cancelTriv` (`X ⊗ Y ≃ Y ⇒ X ≃ R`).

Unlike `Infrastructure/LinePowers.lean` (which needs bases), nothing here chooses a basis, so
it applies to non-free invertible modules over arbitrary bases.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]

section Pow
variable (M N : Type u) [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- `M^{⊗0} ≃ R`. -/
def powZero : ⨂[R]^0 M ≃ₗ[R] R := PiTensorProduct.isEmptyEquiv (Fin 0)

/-- `M^{⊗1} ≃ M`. -/
def powOne : ⨂[R]^1 M ≃ₗ[R] M := PiTensorProduct.subsingletonEquiv 0

/-- `M^{⊗(n+1)} ≃ M^{⊗n} ⊗ M`. -/
def powSucc (n : ℕ) : ⨂[R]^(n + 1) M ≃ₗ[R] ⨂[R]^n M ⊗[R] M :=
  TensorPower.mulEquiv.symm.trans (TensorProduct.congr (LinearEquiv.refl R _) (powOne M))

/-- `M^{⊗2} ≃ M ⊗ M`. -/
def powTwo : ⨂[R]^2 M ≃ₗ[R] M ⊗[R] M :=
  (powSucc M 1).trans (TensorProduct.congr (powOne M) (LinearEquiv.refl R M))

variable {M N} in
/-- Functoriality of `(·)^{⊗n}` in isomorphisms. -/
def powCongr (n : ℕ) (e : M ≃ₗ[R] N) : ⨂[R]^n M ≃ₗ[R] ⨂[R]^n N :=
  PiTensorProduct.congr fun _ => e

/-- `(M ⊗ N)^{⊗n} ≃ M^{⊗n} ⊗ N^{⊗n}`. -/
def powTensor : (n : ℕ) → ⨂[R]^n (M ⊗[R] N) ≃ₗ[R] ⨂[R]^n M ⊗[R] ⨂[R]^n N
  | 0 => (powZero _).trans ((TensorProduct.lid R R).symm.trans
      (TensorProduct.congr (powZero M).symm (powZero N).symm))
  | n + 1 => (powSucc _ n).trans <| (TensorProduct.congr (powTensor n) (LinearEquiv.refl R _)).trans
      <| (TensorProduct.tensorTensorTensorComm R _ _ M N).trans
        (TensorProduct.congr (powSucc M n).symm (powSucc N n).symm)

/-- `(M^{⊗b})^{⊗a} ≃ M^{⊗(a·b)}`. -/
def powMul (b : ℕ) : (a : ℕ) → ⨂[R]^a (⨂[R]^b M) ≃ₗ[R] ⨂[R]^(a * b) M
  | 0 => (powZero _).trans ((powZero M).symm.trans (TensorPower.cast R M (Nat.zero_mul b).symm))
  | a + 1 => (powSucc _ a).trans <| (TensorProduct.congr (powMul b a) (LinearEquiv.refl R _)).trans
      <| TensorPower.mulEquiv.trans (TensorPower.cast R M (Nat.succ_mul a b).symm)

/-- `M^{⊗(a·b)} ≃ M^{⊗(b·a)}` regrouped: `(M^{⊗b})^{⊗a} ≃ (M^{⊗a})^{⊗b}`. -/
def powSwap (a b : ℕ) : ⨂[R]^a (⨂[R]^b M) ≃ₗ[R] ⨂[R]^b (⨂[R]^a M) :=
  (powMul M b a).trans ((TensorPower.cast R M (Nat.mul_comm a b)).trans (powMul M a b).symm)

/-- `M^{⊗2a} ≃ (M ⊗ M)^{⊗a}`. -/
def powDouble (a : ℕ) : ⨂[R]^(a * 2) M ≃ₗ[R] ⨂[R]^a (M ⊗[R] M) :=
  (powMul M 2 a).symm.trans (powCongr a (powTwo M))

instance pow_invertible [Module.Invertible R M] : (n : ℕ) → Module.Invertible R (⨂[R]^n M)
  | 0 => .congr (powZero M).symm
  | n + 1 => haveI := pow_invertible n; .congr (powSucc M n).symm

end Pow

section Lines
variable {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- Evaluation `X ⊗ Hom(X, Y) ≃ Y` for an invertible `X`. -/
def evalEquiv [Module.Invertible R X] : X ⊗[R] (X →ₗ[R] Y) ≃ₗ[R] Y :=
  (TensorProduct.congr (LinearEquiv.refl R X) (homInvEquiv X Y)).trans <|
    (TensorProduct.comm R X _).trans <| (TensorProduct.assoc R Y _ X).trans <|
      (TensorProduct.congr (LinearEquiv.refl R Y) (Module.Invertible.linearEquiv R X)).trans
        (TensorProduct.rid R Y)

/-- `Hom(X, X) ≃ R` for an invertible `X`. -/
def endEquiv [Module.Invertible R X] : (X →ₗ[R] X) ≃ₗ[R] R :=
  ((homSelfTensor (Λ := X) R).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R X) (TensorProduct.rid R X))).symm

end Lines

section Move
variable {X Y Z : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid Z] [Module R Z]

/-- Moving an invertible factor across: `X ⊗ Y ≃ Z` gives `X ≃ Z ⊗ Y^∨`. -/
def moveRight [Module.Invertible R Y] (e : X ⊗[R] Y ≃ₗ[R] Z) : X ≃ₗ[R] Z ⊗[R] Module.Dual R Y :=
  (TensorProduct.rid R X).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl R X)
      ((Module.Invertible.linearEquiv R Y).symm.trans (TensorProduct.comm R _ Y))).trans <|
      (TensorProduct.assoc R X Y _).symm.trans (TensorProduct.congr e (LinearEquiv.refl R _))

/-- Cancel an invertible factor: `X ⊗ Y ≃ Y` gives `X ≃ R`. -/
def cancelTriv [Module.Invertible R Y] (e : X ⊗[R] Y ≃ₗ[R] Y) : X ≃ₗ[R] R :=
  (moveRight e).trans ((TensorProduct.comm R Y _).trans (Module.Invertible.linearEquiv R Y))

end Move

end ArithCoh.Deligne.RR
