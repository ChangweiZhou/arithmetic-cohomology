module

public import RequestProject.Mumford.DiagonalPowers
public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.Mumford.InvolutionSplit

/-!
# Actual exact rows of diagonal powers

Each row `I^(n+1) -> I^n -> I^n/I^(n+1)` is produced from the
actual ideal inclusions and quotient maps. The rows commute with factor
interchange. The zero-degree diagonal row also uses the actual
multiplication map, with exactness and surjectivity proved.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

theorem diagonalPower_next_le (n : ℕ) :
    diagonalPowerModule R S (n + 1) ≤ diagonalPowerModule R S n :=
  Ideal.pow_le_pow_right (Nat.le_succ n)

/-- The actual inclusion of successive powers. -/
def diagonalPowerInclusion (n : ℕ) :
    diagonalPowerModule R S (n + 1) →ₗ[R] diagonalPowerModule R S n :=
  Submodule.inclusion (diagonalPower_next_le R S n)

/-- No exactness premise is required for the diagonal-power row. -/
def diagonalPowerExactRow (n : ℕ) : DRR.InsertionMaps.ExactRow R
    (diagonalPowerModule R S (n + 1)) (diagonalPowerModule R S n)
    (diagonalGradedPiece R S n) where
  i := diagonalPowerInclusion R S n
  q := (diagonalPowerNext R S n).mkQ
  injective := Submodule.inclusion_injective _
  surjective := (diagonalPowerNext R S n).mkQ_surjective
  exact := LinearMap.exact_iff.mpr (by
    dsimp only [diagonalPowerInclusion]
    rw [Submodule.ker_mkQ, Submodule.range_inclusion]
    rfl)

theorem diagonalPower_inclusion_swap (n : ℕ) :
    (diagonalPowerInclusion R S n).comp (diagonalPowerSwap R S (n + 1)) =
      (diagonalPowerSwap R S n).comp (diagonalPowerInclusion R S n) := by
  apply LinearMap.ext
  intro x
  rfl

theorem diagonalPower_quotient_swap (n : ℕ) :
    (diagonalPowerExactRow R S n).q.comp (diagonalPowerSwap R S n) =
      (diagonalGradedSwap R S n).comp (diagonalPowerExactRow R S n).q := by
  apply LinearMap.ext
  intro x
  rfl

/-- The actual affine diagonal inclusion and multiplication map. -/
def diagonalMultiplicationRow : DRR.InsertionMaps.ExactRow R
    (diagonalPowerModule R S 1) (S ⊗[R] S) S where
  i := (diagonalPowerModule R S 1).subtype
  q := (Algebra.TensorProduct.lmul' R).toLinearMap
  injective := Subtype.val_injective
  surjective := by
    intro s
    exact ⟨s ⊗ₜ[R] (1 : S), by simp⟩
  exact := LinearMap.exact_iff.mpr (by
    rw [Submodule.range_subtype]
    ext x
    change Algebra.TensorProduct.lmul' R x = 0 ↔
      x ∈ (KaehlerDifferential.ideal R S) ^ 1
    rw [Submodule.pow_one]
    rfl)

theorem diagonalMultiplication_inclusion_swap :
    (diagonalMultiplicationRow R S).i.comp (diagonalPowerSwap R S 1) =
      (diagonalSwap R S).toLinearMap.comp (diagonalMultiplicationRow R S).i := by
  apply LinearMap.ext
  intro x
  rfl

/-- The diagonal quotient has trivial action, proved using multiplication. -/
theorem diagonalMultiplication_quotient_swap :
    (diagonalMultiplicationRow R S).q.comp (diagonalSwap R S).toLinearMap =
      (diagonalMultiplicationRow R S).q := by
  apply LinearMap.ext
  intro x
  exact diagonalSwap_lmul R S x

/-- The diagonal ideal and structure module have canonically identical
minus parts, because their actual quotient has trivial action. -/
def diagonalMinusIdealEquiv [Invertible (2 : R)] :
    InvolutionSplit.minusSubmodule (diagonalPowerSwap R S 1) ≃ₗ[R]
      InvolutionSplit.minusSubmodule (diagonalSwap R S).toLinearMap :=
  InvolutionSplit.minusInclusionEquiv (diagonalPowerSwap R S 1)
    (diagonalSwap R S).toLinearMap (by
      intro x
      apply Subtype.ext
      exact diagonalSwap_twice R S x)
    (diagonalMultiplicationRow R S) (diagonalMultiplication_inclusion_swap R S)
    (diagonalMultiplication_quotient_swap R S)

@[simp] theorem diagonalMinusIdealEquiv_coe [Invertible (2 : R)]
    (x : InvolutionSplit.minusSubmodule (diagonalPowerSwap R S 1)) :
    (diagonalMinusIdealEquiv R S x : S ⊗[R] S) = x.val.val := rfl

end ArithCoh.Mumford
