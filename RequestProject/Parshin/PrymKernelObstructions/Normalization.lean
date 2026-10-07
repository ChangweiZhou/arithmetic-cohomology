module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymKernelObstructions

/-!
These are identities in an arbitrary additive group, which can be applied to
an actual Picard group once the relevant line bundles and determinant
isomorphisms have been constructed. No moduli stack, arithmetic Picard group,
descent datum, or geometric metric is postulated by this module.
-/

section PicardIdentities
variable {A : Type*} [AddCommGroup A]

/-- Additive class of the proposed reference-free normalization. -/
def normalizedPacketClass (n : ℤ) (E F : A) : A := n • F - (2 : ℤ) • E

/-- Additive class of the full-packet comparison line. -/
def fullComparisonClass (E F K : A) : A := F - E + K

/-- The exact kernel term remaining in the normalized construction. -/
def normalizedKernelClass (n : ℤ) (E K : A) : A :=
  (n - 2) • E - n • K

/-- Generic determinant ledger: the reference-free normalization retains a
kernel term, rather than discarding the improvement from redundancy. -/
theorem normalization_factorization (n : ℤ) (E F K : A) :
    normalizedPacketClass n E F =
      n • fullComparisonClass E F K + normalizedKernelClass n E K := by
  simp only [normalizedPacketClass, fullComparisonClass, normalizedKernelClass,
    smul_add, smul_sub, sub_smul]
  abel

theorem normalization63_factorization (E F K : A) :
    normalizedPacketClass 63 E F =
      (63 : ℤ) • fullComparisonClass E F K +
        ((61 : ℤ) • E - (63 : ℤ) • K) := by
  simpa [normalizedKernelClass] using normalization_factorization 63 E F K

/-- The smooth genus-three class is 441λ. The bundle-class identifications
are displayed hypotheses, not a formalization of GRR or the universal family. -/
theorem smooth_normalized_class (lambda E F : A)
    (hE : E = (189 : ℤ) • lambda) (hF : F = (13 : ℤ) • lambda) :
    normalizedPacketClass 63 E F = (441 : ℤ) • lambda := by
  simp only [normalizedPacketClass, hE, hF, smul_smul]
  norm_num
  abel

theorem smooth_full_comparison_class (lambda E F K : A)
    (hE : E = (189 : ℤ) • lambda) (hF : F = (13 : ℤ) • lambda)
    (hK : K = (176 : ℤ) • lambda) : fullComparisonClass E F K = 0 := by
  simp only [fullComparisonClass, hE, hF, hK]
  abel

theorem smooth_normalized_kernel_class (lambda E K : A)
    (hE : E = (189 : ℤ) • lambda) (hK : K = (176 : ℤ) • lambda) :
    normalizedKernelClass 63 E K = (441 : ℤ) • lambda := by
  simp only [normalizedKernelClass, hE, hK, smul_smul]
  norm_num
  abel

/-- Sum of the formal ordered distinct-pair classes. No square detector is
assumed invertible to form or compute these additive classes. -/
def orderedPairClassSum (F : A) (block : Fin 63 → A) : A :=
  ∑ i : Fin 63, ∑ j ∈ Finset.univ.erase i, (F - block i - block j)

theorem orderedPairClassSum_identity (F : A) (block : Fin 63 → A) :
    orderedPairClassSum F block =
      (62 : ℤ) • normalizedPacketClass 63 (∑ i, block i) F := by
  classical
  have hRow (i : Fin 63) :
      (∑ j ∈ Finset.univ.erase i, (F - block i - block j)) =
        (62 : ℤ) • F - (61 : ℤ) • block i - ∑ j, block j := by
    have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin 63))
      (fun j => F - block i - block j) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at hErase
    have hRowAll :
        (∑ j ∈ Finset.univ.erase i, (F - block i - block j)) =
          (63 : ℕ) • F - (63 : ℕ) • block i - (∑ j, block j) -
            (F - block i - block i) := by
      simpa only [Finset.sum_sub_distrib, Finset.sum_const] using
        eq_sub_of_add_eq hErase
    rw [hRowAll]
    abel
  unfold orderedPairClassSum
  simp_rw [hRow]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, normalizedPacketClass, smul_sub,
    smul_smul]
  norm_num
  abel

end PicardIdentities

section ScalarBudget

/-- Exact scalar identity for the average normalization. Its identification
with arithmetic degrees of geometric metrized lines remains a separate input. -/
theorem average_normalization_identity (average full source kernel : ℝ)
    (hAverage : average = full + (61 / 63 : ℝ) * source - kernel) :
    63 * average = 63 * full + 61 * source - 63 * kernel := by
  linarith

/-- An upper budget on the normalized average is precisely a LOWER budget
on the kernel degree, with every source and full-comparison term retained. -/
theorem kernel_lower_budget_iff (average full source kernel D C : ℝ)
    (hAverage : average = full + (61 / 63 : ℝ) * source - kernel) :
    average ≤ (4 / 3 : ℝ) * D + C ↔
      kernel ≥ (61 / 63 : ℝ) * source + full - (4 / 3 : ℝ) * D - C := by
  constructor <;> intro h <;> linarith

/-- The lower-budget deficit and upper-budget excess agree exactly. -/
theorem kernel_budget_excess_identity (average full source kernel D C : ℝ)
    (hAverage : average = full + (61 / 63 : ℝ) * source - kernel) :
    average - ((4 / 3 : ℝ) * D + C) =
      ((61 / 63 : ℝ) * source + full - (4 / 3 : ℝ) * D - C) - kernel := by
  linarith

end ScalarBudget

section Involution
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- An actual involution has a determinant character whose square is one.
This is the linear-algebra cancellation used by the exponent two in the
normalization; descent of a geometric line bundle is not asserted here. -/
theorem involution_determinant_square (A : Matrix I I R) (hA : A * A = 1) :
    A.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_one] at h
  simpa only [pow_two] using h

end Involution
end ArithCoh.Parshin.PrymKernelObstructions
