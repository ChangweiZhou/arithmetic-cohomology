module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # The actual infinite coefficient sewing operator

Fixed kernel columns act by coefficient evaluation and rank-one synthesis.
Their growth bound gives an absolutely convergent operator series with an
explicit O(|τ|) norm bound. No contraction or sewing solution is assumed.

Geometric production of the fixed columns from the normalization's canonical
third-kind differential kernel remains a separate obligation. This module
is the infinite analytic operator construction, not a Fay period theorem.
-/

@[expose] public noncomputable section

open Set Topology
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

abbrev CoeffIndex := Fin 2 × ℕ
abbrev CoeffSpace := CoeffIndex →ᵇ ℂ
abbrev CoeffOperator := CoeffSpace →L[ℂ] CoeffSpace

/-- Fixed regular Cauchy-kernel coefficients. The growth bound is on the
fixed kernel columns, independent of the smoothing parameter. -/
structure KernelColumns where
  value : Fin 2 → ℕ → CoeffIndex → ℂ
  C : ℝ
  R : ℝ
  nonneg_C : 0 ≤ C
  nonneg_R : 0 ≤ R
  bound : ∀ j n i, ‖value j n i‖ ≤ C * R ^ n

def KernelColumns.column (K : KernelColumns) (j : Fin 2) (n : ℕ) : CoeffSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (K.value j n) (K.C * K.R ^ n) (K.bound j n)

theorem KernelColumns.column_norm (K : KernelColumns) (j : Fin 2) (n : ℕ) :
    ‖K.column j n‖ ≤ K.C * K.R ^ n :=
  (BoundedContinuousFunction.norm_le (mul_nonneg K.nonneg_C (pow_nonneg K.nonneg_R n))).mpr (K.bound j n)

/-- Actual coefficient evaluation followed by synthesis of a fixed column. -/
def KernelColumns.rank (K : KernelColumns) (j : Fin 2) (n : ℕ) : CoeffOperator :=
  (BoundedContinuousFunction.evalCLM ℂ (j, n) : CoeffSpace →L[ℂ] ℂ).smulRight (K.column j n)

theorem KernelColumns.rank_norm (K : KernelColumns) (j : Fin 2) (n : ℕ) :
    ‖K.rank j n‖ ≤ K.C * K.R ^ n := by
  apply le_trans ?_ (K.column_norm j n)
  apply (K.rank j n).opNorm_le_bound (norm_nonneg (K.column j n))
  intro a
  change ‖a (j, n) • K.column j n‖ ≤ ‖K.column j n‖ * ‖a‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm (j, n)) (norm_nonneg _)).trans_eq (mul_comm _ _)

def KernelColumns.mode (K : KernelColumns) (n : ℕ) : CoeffOperator := K.rank 0 n + K.rank 1 n

theorem KernelColumns.mode_apply (K : KernelColumns) (n : ℕ) (a : CoeffSpace) (i : CoeffIndex) :
    K.mode n a i = a (0, n) * K.value 0 n i + a (1, n) * K.value 1 n i := rfl

theorem KernelColumns.mode_norm (K : KernelColumns) (n : ℕ) : ‖K.mode n‖ ≤ 2 * K.C * K.R ^ n := by
  apply (norm_add_le _ _).trans
  linarith [K.rank_norm 0 n, K.rank_norm 1 n]

def KernelColumns.term (K : KernelColumns) (τ : ℂ) (n : ℕ) : CoeffOperator := τ ^ (n + 1) • K.mode n

theorem KernelColumns.term_norm (K : KernelColumns) (τ : ℂ) (n : ℕ) :
    ‖K.term τ n‖ ≤ (2 * K.C * ‖τ‖) * (K.R * ‖τ‖) ^ n := by
  rw [KernelColumns.term, norm_smul, norm_pow]
  calc
    ‖τ‖ ^ (n + 1) * ‖K.mode n‖ ≤ ‖τ‖ ^ (n + 1) * (2 * K.C * K.R ^ n) :=
      mul_le_mul_of_nonneg_left (K.mode_norm n) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem KernelColumns.term_summable (K : KernelColumns) (τ : ℂ) (hτ : K.R * ‖τ‖ < 1) :
    Summable (K.term τ) :=
  ((summable_geometric_of_lt_one (mul_nonneg K.nonneg_R (norm_nonneg τ)) hτ).mul_left
    (2 * K.C * ‖τ‖)).of_norm_bounded (K.term_norm τ)

/-- The actual infinite sewing operator, assembled from fixed columns. -/
def KernelColumns.sewingOperator (K : KernelColumns) (τ : ℂ) : CoeffOperator := ∑' n, K.term τ n

theorem KernelColumns.sewingOperator_norm (K : KernelColumns) (τ : ℂ) (hτ : K.R * ‖τ‖ < 1) :
    ‖K.sewingOperator τ‖ ≤ (2 * K.C * ‖τ‖) / (1 - K.R * ‖τ‖) := by
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg K.nonneg_R (norm_nonneg τ)) hτ).mul_left
    (2 * K.C * ‖τ‖)
  simpa only [div_eq_mul_inv] using tsum_of_norm_bounded hg (K.term_norm τ)

/-- The coordinate formula is the actual infinite kernel matrix applied to
both input coefficient sequences, not a postulated operator action. -/
theorem KernelColumns.sewingOperator_apply (K : KernelColumns) (τ : ℂ) (hτ : K.R * ‖τ‖ < 1)
    (a : CoeffSpace) (i : CoeffIndex) :
    K.sewingOperator τ a i = ∑' n, τ ^ (n + 1) *
      (a (0, n) * K.value 0 n i + a (1, n) * K.value 1 n i) := by
  let L : CoeffOperator →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ i).comp (ContinuousLinearMap.apply ℂ CoeffSpace a)
  have h := L.hasSum (K.term_summable τ hτ).hasSum
  change L (∑' n, K.term τ n) = _
  rw [← h.tsum_eq]
  apply tsum_congr
  intro n
  rfl

theorem KernelColumns.sewingOperator_zero (K : KernelColumns) : K.sewingOperator 0 = 0 := by
  have hz (n : ℕ) : K.term (0 : ℂ) n = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    apply BoundedContinuousFunction.ext
    intro i
    change (0 : ℂ) ^ (n + 1) * (K.mode n a i) = 0
    simp
  simp only [KernelColumns.sewingOperator, hz, tsum_zero]

end ArithCoh.Jorgenson.Degeneration.Fay
