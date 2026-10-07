import RequestProject.Parshin.PrymCorrelatedPacket.CorrelatedLedger
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCorrelatedPacket

/-!
General-genus rank normalization, with standard geometric inputs explicit.

The unordered degree-two monomial indices below are actual finite types.
Their cardinality is not a theorem identifying a geometric symmetric
square's rank. Applying the rank ratio to geometry requires the standard
dimensions h0(omega eta) = g-1 and h0(omega^2) = 3(g-1), together with
the supplied identification of symmetric-square monomial bases.
Likewise, the block degree formula sym_eta = g q_eta + metric_eta is an
input: neither the determinant-of-cohomology producer nor a general
geometric symmetric-quotient metric identity is constructed here.

All metric and integral comparison corrections are measured variables.
The final RR calculation invokes the existing individual RR consumer;
it supplies no RR theorem or universal height inequality. The elementary
positive number 2^(2g)-1 is not identified with a Jacobian torsion scheme.
-/

/-- Actual unordered quadratic monomial indices on g-1 symbols. -/
abbrev SymmetricMonomialIndices (g : ℕ) := Sym2 (Fin (g - 1))

/-- Actual mixed quadratic indices, excluding the diagonal squares. -/
abbrev MixedMonomialIndices (g : ℕ) :=
  {p : SymmetricMonomialIndices g // ¬p.IsDiag}

/-- The rank-normalized weight, when the standard source and target
dimension formulas are independently justified. -/
def generalRankWeight (g N : ℕ) : ℝ := 6 / ((N : ℝ) * (g : ℝ))

/-- An elementary integer expression; no torsion-point count is asserted. -/
def standardRootCount (g : ℕ) : ℕ := 2 ^ (2 * g) - 1

theorem symmetric_monomial_count (g : ℕ) (hg : 1 ≤ g) :
    Fintype.card (SymmetricMonomialIndices g) = g.choose 2 := by
  rw [Sym2.card, Fintype.card_fin]
  congr 1
  omega

theorem symmetric_monomial_count_real (g : ℕ) (hg : 1 ≤ g) :
    (Fintype.card (SymmetricMonomialIndices g) : ℝ) =
      (g : ℝ) * ((g : ℝ) - 1) / 2 := by
  rw [symmetric_monomial_count g hg]
  exact Nat.cast_choose_two ℝ g

theorem mixed_monomial_count_real (g : ℕ) (hg : 2 ≤ g) :
    (Fintype.card (MixedMonomialIndices g) : ℝ) =
      ((g : ℝ) - 1) * ((g : ℝ) - 2) / 2 := by
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin, Nat.cast_choose_two]
  rw [Nat.cast_sub (by omega : 1 ≤ g)]
  simp only [Nat.cast_one]
  ring

/-- Exact rank ratio from the standard geometric dimension statements,
which are explicit hypotheses rather than a fabricated rank structure. -/
theorem rank_ratio_from_standard_dimensions (g N sourceRank targetRank : ℕ)
    (hg : 2 ≤ g) (hN : 0 < N)
    (hsource : sourceRank = N * Fintype.card (SymmetricMonomialIndices g))
    (htarget : targetRank = 3 * (g - 1)) :
    (targetRank : ℝ) / (sourceRank : ℝ) = generalRankWeight g N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hgm : (g : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  rw [hsource, htarget, Nat.cast_mul, Nat.cast_mul,
    symmetric_monomial_count_real g (by omega), Nat.cast_sub (by omega : 1 ≤ g)]
  unfold generalRankWeight
  norm_num
  field_simp [hNr, hgr, hgm]
  ring

/-- The block determinant exponent g converts the rank weight to the
same six-per-root average in every genus at least two. -/
theorem rank_weight_times_block_exponent (g N : ℕ) (hg : 2 ≤ g) (hN : 0 < N) :
    generalRankWeight g N * (g : ℝ) = 6 / (N : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  unfold generalRankWeight
  field_simp [hNr, hgr]

theorem rank_weight_genus_three (N : ℕ) (hN : 0 < N) :
    generalRankWeight 3 N = 2 / (N : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  unfold generalRankWeight
  norm_num
  field_simp [hNr]
  norm_num

theorem standard_root_count_positive (g : ℕ) (hg : 2 ≤ g) :
    0 < standardRootCount g := by
  have hp : 1 < (2 : ℕ) ^ (2 * g) := one_lt_pow' (by decide) (by omega)
  unfold standardRootCount
  omega

theorem standard_root_count_genus_three : standardRootCount 3 = 63 := by decide

variable {I : Type*} [Fintype I]

/-- The supplied determinant-degree identities are summed, retaining
the separate measured metric terms and the source comparison cE. -/
theorem rank_normalized_source_degree_ledger
    (g : ℕ) (hg : 2 ≤ g) (hN : 0 < Fintype.card I)
    (q sym metric : I → ℝ) (source cE : ℝ)
    (hsym : ∀ i, sym i = (g : ℝ) * q i + metric i)
    (hsource : source = (∑ i, sym i) + cE) :
    generalRankWeight g (Fintype.card I) * source =
      (6 / (Fintype.card I : ℝ)) * (∑ i, q i) +
        generalRankWeight g (Fintype.card I) * ((∑ i, metric i) + cE) := by
  have hw := rank_weight_times_block_exponent g (Fintype.card I) hg hN
  have hs : (∑ i, sym i) = (g : ℝ) * (∑ i, q i) + ∑ i, metric i := by
    simp_rw [hsym]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsource, hs]
  calc
    _ = (generalRankWeight g (Fintype.card I) * (g : ℝ)) * (∑ i, q i) +
        generalRankWeight g (Fintype.card I) * ((∑ i, metric i) + cE) := by ring
    _ = _ := by rw [hw]

/-- Correcting the measured metric and both integral comparisons
recovers the genus-independent Quillen average. -/
theorem rank_normalized_measured_correction
    (g : ℕ) (hg : 2 ≤ g) (hN : 0 < Fintype.card I)
    (q sym metric : I → ℝ) (q₂ source target cE cF : ℝ)
    (hsym : ∀ i, sym i = (g : ℝ) * q i + metric i)
    (hsource : source = (∑ i, sym i) + cE) (htarget : target = q₂ + cF) :
    target - generalRankWeight g (Fintype.card I) * source +
      generalRankWeight g (Fintype.card I) * ((∑ i, metric i) + cE) - cF =
      q₂ - (6 / (Fintype.card I : ℝ)) * ∑ i, q i := by
  rw [rank_normalized_source_degree_ledger g hg hN q sym metric source cE hsym hsource,
    htarget]
  ring

/-- Standard individual RR inputs, after the independently measured
metric corrections, imply the same 7W-5D ledger in every genus at least
two and for every positive number of root blocks. No bound is supplied. -/
theorem rank_normalized_corrected_RR
    (g : ℕ) (hg : 2 ≤ g) (hN : 0 < Fintype.card I)
    (q V error sym metric : I → ℝ)
    (q₂ W D κ d targetError source target cE cF : ℝ)
    (hsym : ∀ i, sym i = (g : ℝ) * q i + metric i)
    (hsource : source = (∑ i, sym i) + cE) (htarget : target = q₂ + cF)
    (h₂ : 12 * q₂ = 13 * W + D + κ * d + targetError)
    (hroot : ∀ i, 12 * q i = W + D + 6 * V i + κ * d + error i) :
    12 * (target - generalRankWeight g (Fintype.card I) * source +
      generalRankWeight g (Fintype.card I) * ((∑ i, metric i) + cE) - cF +
      (3 / (Fintype.card I : ℝ)) * (∑ i, V i) + (5 / 12 : ℝ) * κ * d -
      PrymTorsionBudget.averagedRRError error targetError / 12) = 7 * W - 5 * D := by
  rw [rank_normalized_measured_correction g hg hN q sym metric
    q₂ source target cE cF hsym hsource htarget]
  exact corrected_RR hN q V error q₂ W D κ d targetError h₂ hroot

/-- Conditional standard symmetric-quotient normalization. The actual
mixed-monomial count is proved above; its relation to a geometric metric
is precisely `hmetric`, not a hidden premise or a constructed metric. -/
theorem rank_normalized_mixed_metric_correction
    (g : ℕ) (hg : 2 ≤ g) (hN : 0 < Fintype.card I) (metric : I → ℝ) (d : ℝ)
    (hmetric : ∀ i, metric i =
      ((Fintype.card (MixedMonomialIndices g) : ℝ) / 2) * d * Real.log 2) :
    generalRankWeight g (Fintype.card I) * (∑ i, metric i) =
      (3 * ((g : ℝ) - 1) * ((g : ℝ) - 2) / (2 * (g : ℝ))) * d * Real.log 2 := by
  have hNr : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  simp_rw [hmetric]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, nsmul_eq_mul]
  rw [mixed_monomial_count_real g hg]
  unfold generalRankWeight
  field_simp [hNr, hgr]
  ring

theorem mixed_metric_coefficient_genus_three (d : ℝ) :
    (3 * ((3 : ℝ) - 1) * ((3 : ℝ) - 2) / (2 * (3 : ℝ))) * d * Real.log 2 =
      d * Real.log 2 := by norm_num

end ArithCoh.Parshin.PrymCorrelatedPacket
