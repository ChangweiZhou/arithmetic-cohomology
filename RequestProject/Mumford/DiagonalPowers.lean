module

public import RequestProject.Mumford.DiagonalCotangent
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Factor interchange on actual powers of the diagonal ideal

The factor swap acts by `(-1)^n` on `I^n/I^(n+1)`. The proof uses
the actual multiplication-kernel diagonal ideal, rather than a stipulated
character on an abstract line. It applies over every commutative base ring.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- Every element has swap difference in the actual diagonal kernel. -/
theorem diagonalSwap_sub_mem (x : S ⊗[R] S) :
    diagonalSwap R S x - x ∈ KaehlerDifferential.ideal R S := by
  change Algebra.TensorProduct.lmul' R (diagonalSwap R S x - x) = 0
  rw [map_sub, diagonalSwap_lmul, sub_self]

/-- The factor swap preserves every power of the diagonal ideal. -/
theorem diagonalSwap_mem_power (n : ℕ) {x : S ⊗[R] S}
    (hx : x ∈ (KaehlerDifferential.ideal R S) ^ n) :
    diagonalSwap R S x ∈ (KaehlerDifferential.ideal R S) ^ n := by
  induction n generalizing x with
  | zero => simpa only [Submodule.pow_zero, Ideal.one_eq_top] using Submodule.mem_top
  | succ n ih =>
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (ih ha) (diagonalSwap_mem R S hb)
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

/-- On each actual successive quotient, the swap has the expected sign. -/
theorem diagonalSwap_sub_sign_mem (n : ℕ) {x : S ⊗[R] S}
    (hx : x ∈ (KaehlerDifferential.ideal R S) ^ n) :
    diagonalSwap R S x - (-1 : S ⊗[R] S) ^ n * x ∈
      (KaehlerDifferential.ideal R S) ^ (n + 1) := by
  induction n generalizing x with
  | zero => simpa only [zero_add, pow_zero, one_mul, Submodule.pow_one] using
      diagonalSwap_sub_mem R S x
  | succ n ih =>
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hfirst : (diagonalSwap R S b + b) * diagonalSwap R S a ∈
          (KaehlerDifferential.ideal R S) ^ (n + 2) := by
        have h := Submodule.mul_mem_mul
          (diagonalSwap_add_mem_square R S hb) (diagonalSwap_mem_power R S n ha)
        simpa only [← Ideal.IsTwoSided.pow_add, Nat.add_comm 2 n] using h
      have hsecond : b * (diagonalSwap R S a - (-1 : S ⊗[R] S) ^ n * a) ∈
          (KaehlerDifferential.ideal R S) ^ (n + 2) := by
        have hb' : b ∈ (KaehlerDifferential.ideal R S) ^ 1 := by
          simpa only [Submodule.pow_one] using hb
        have h := Submodule.mul_mem_mul hb' (ih ha)
        simpa only [← Ideal.IsTwoSided.pow_add,
          Nat.add_comm 1 (n + 1), Nat.add_assoc] using h
      have heq : diagonalSwap R S (a * b) - (-1 : S ⊗[R] S) ^ (n + 1) * (a * b) =
          (diagonalSwap R S b + b) * diagonalSwap R S a -
            b * (diagonalSwap R S a - (-1 : S ⊗[R] S) ^ n * a) := by
        rw [map_mul, pow_succ]
        ring
      rw [heq]
      exact Ideal.sub_mem _ hfirst hsecond
    · intro a b ha hb
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

/-- The actual `n`th power, viewed over the base ring. -/
def diagonalPowerModule (n : ℕ) : Submodule R (S ⊗[R] S) :=
  ((KaehlerDifferential.ideal R S) ^ n).restrictScalars R

/-- The next power as a submodule of the current power. -/
def diagonalPowerNext (n : ℕ) : Submodule R (diagonalPowerModule R S n) :=
  (diagonalPowerModule R S (n + 1)).comap (diagonalPowerModule R S n).subtype

/-- The actual successive quotient of powers of the diagonal ideal. -/
abbrev diagonalGradedPiece (n : ℕ) :=
  diagonalPowerModule R S n ⧸ diagonalPowerNext R S n

/-- Factor interchange restricted to the actual power module. -/
def diagonalPowerSwap (n : ℕ) :
    diagonalPowerModule R S n →ₗ[R] diagonalPowerModule R S n where
  toFun x := ⟨diagonalSwap R S x, diagonalSwap_mem_power R S n x.2⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (diagonalSwap R S) (x : S ⊗[R] S) (y : S ⊗[R] S)
  map_smul' r x := by
    apply Subtype.ext
    exact (diagonalSwap R S).toLinearMap.map_smul r (x : S ⊗[R] S)

/-- The action is induced on the actual quotient from the actual factor swap. -/
def diagonalGradedSwap (n : ℕ) :
    diagonalGradedPiece R S n →ₗ[R] diagonalGradedPiece R S n :=
  (diagonalPowerNext R S n).mapQ (diagonalPowerNext R S n)
    (diagonalPowerSwap R S n) (by
      intro x hx
      exact diagonalSwap_mem_power R S (n + 1) hx)

/-- Every degree has the sign forced by the actual diagonal kernel calculation. -/
theorem diagonalGradedSwap_apply (n : ℕ) (eta : diagonalGradedPiece R S n) :
    diagonalGradedSwap R S n eta = (-1 : R) ^ n • eta := by
  obtain ⟨x, rfl⟩ := (diagonalPowerNext R S n).mkQ_surjective eta
  change (diagonalPowerNext R S n).mkQ (diagonalPowerSwap R S n x) =
    (-1 : R) ^ n • (diagonalPowerNext R S n).mkQ x
  rw [← map_smul]
  apply (Submodule.Quotient.eq (diagonalPowerNext R S n)).mpr
  change diagonalSwap R S (x : S ⊗[R] S) - (-1 : R) ^ n • (x : S ⊗[R] S) ∈
    (KaehlerDifferential.ideal R S) ^ (n + 1)
  rw [Algebra.smul_def, map_pow, map_neg, map_one]
  exact diagonalSwap_sub_sign_mem R S n x.2

theorem diagonalGradedSwap_eq_sign (n : ℕ) :
    diagonalGradedSwap R S n = (-1 : R) ^ n •
      (LinearMap.id : diagonalGradedPiece R S n →ₗ[R] diagonalGradedPiece R S n) := by
  apply LinearMap.ext
  intro eta
  exact diagonalGradedSwap_apply R S n eta

end ArithCoh.Mumford
