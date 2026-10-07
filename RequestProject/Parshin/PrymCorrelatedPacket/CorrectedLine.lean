import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Parshin.PrymTorsionBudget.FullPacket

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymCorrelatedPacket

/-!
An actual corrected tensor line built from supplied metrized fractional
ideals. All lattices and log metrics come from the inputs by tensor powers,
duals, and finite tensor products. Their identification with geometric
Deligne, determinant-of-cohomology, constant, and RR error lines remains
external. The degree conclusion is derived from individual RR equalities;
neither the final degree nor any desired upper bound is a hypothesis.
-/

variable {K : Type*} [Field K] [NumberField K]
open MetrizedFractionalLine PrymAdelicPacket

theorem tensorPower_lattice (L : MetrizedFractionalLine K) (n : ℕ) :
    (L.tensorPower n).lattice = L.lattice ^ n := by
  induction n with
  | zero => simp [tensorPower, MetrizedFractionalLine.unit]
  | succ n ih =>
    change (L.tensorPower n).lattice * L.lattice = L.lattice ^ (n+1)
    rw [ih, pow_succ]

theorem tensorPower_logMetric (L : MetrizedFractionalLine K) (n : ℕ)
    (w : InfinitePlace K) :
    (L.tensorPower n).logMetric w = (n : ℝ) * L.logMetric w := by
  induction n with
  | zero => simp [tensorPower, MetrizedFractionalLine.unit]
  | succ n ih =>
    change (L.tensorPower n).logMetric w + L.logMetric w =
      ((n+1 : ℕ) : ℝ) * L.logMetric w
    rw [ih]
    push_cast
    ring

/-- H_Q^12 tensor V^36 tensor C^315 tensor epsilon_2^(-63)
tensor (product epsilon_eta)^6. These are genuine tensor operations on
the supplied lines, with no choice of a metric to force an inequality. -/
def correctedLine (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) :
    MetrizedFractionalLine K :=
  (((((fractionalPacket target roots).tensorPower 12).tensor
    ((finiteTensor verticalLines).tensorPower 36)).tensor
    (constantLine.tensorPower 315)).tensor
    (errorTarget.dual.tensorPower 63)).tensor
    ((finiteTensor errorRootLines).tensorPower 6)

/-- The finite lattice is the actual product of the specified powers. -/
theorem correctedLine_lattice (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).lattice =
      (fractionalPacket target roots).lattice ^ 12 *
        (∏ i, (verticalLines i).lattice) ^ 36 * constantLine.lattice ^ 315 *
        (errorTarget.lattice⁻¹) ^ 63 * (∏ i, (errorRootLines i).lattice) ^ 6 := by
  simp only [correctedLine, MetrizedFractionalLine.tensor, tensorPower_lattice,
    MetrizedFractionalLine.finiteTensor, MetrizedFractionalLine.dual]

/-- Each archimedean log metric retains all correction lines with exactly
the same powers as the integral tensor construction. -/
theorem correctedLine_logMetric (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).logMetric w =
      12 * (fractionalPacket target roots).logMetric w +
        36 * (∑ i, (verticalLines i).logMetric w) + 315 * constantLine.logMetric w -
        63 * errorTarget.logMetric w + 6 * (∑ i, (errorRootLines i).logMetric w) := by
  simp only [correctedLine, MetrizedFractionalLine.tensor, tensorPower_logMetric,
    MetrizedFractionalLine.finiteTensor, MetrizedFractionalLine.dual, Nat.cast_ofNat]
  ring

/-- Tensor-degree compatibility computes the corrected degree from the
actual input lines, preserving both RR error-line contributions. -/
theorem correctedLine_degree (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).degree =
      12 * (fractionalPacket target roots).degree + 36 * (∑ i, (verticalLines i).degree) +
        315 * constantLine.degree - 63 * errorTarget.degree +
        6 * (∑ i, (errorRootLines i).degree) := by
  simp only [correctedLine, tensor_degree, tensorPower_degree, finiteTensor_degree,
    dual_degree, Nat.cast_ofNat]
  ring

/-- The normalized correlated Quillen ledger is the degree of the
constructed line; the averaged RR error is not silently discarded. -/
theorem correctedLine_normalized_degree (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).degree / 756 =
      target.degree - (2/21 : ℝ) * (∑ i, (roots i).degree) +
        (1/21 : ℝ) * (∑ i, (verticalLines i).degree) + (5/12 : ℝ) * constantLine.degree -
        PrymTorsionBudget.averagedRRError (fun i => (errorRootLines i).degree)
          errorTarget.degree / 12 := by
  rw [correctedLine_degree, fractionalPacket_degree_63]
  norm_num [PrymTorsionBudget.averagedRRError]
  ring

/-- Each supplied individual RR equality is used before cancellation.
No final packet-degree identity is assumed. -/
theorem correctedLine_RR_degree (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) (W D : ℝ)
    (hTarget : 12 * target.degree =
      13 * W + D + constantLine.degree + errorTarget.degree)
    (hRoots : ∀ i, 12 * (roots i).degree =
      W + D + 6 * (verticalLines i).degree + constantLine.degree + (errorRootLines i).degree) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).degree =
      441 * W - 315 * D := by
  have hsum : 12 * (∑ i, (roots i).degree) =
      63 * (W + D + constantLine.degree) + 6 * (∑ i, (verticalLines i).degree) +
        ∑ i, (errorRootLines i).degree := by
    have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => hRoots i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
    linear_combination h
  rw [correctedLine_degree, fractionalPacket_degree_63]
  linear_combination 63 * hTarget - 6 * hsum

theorem correctedLine_RR_normalized (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K) (W D : ℝ)
    (hTarget : 12 * target.degree =
      13 * W + D + constantLine.degree + errorTarget.degree)
    (hRoots : ∀ i, 12 * (roots i).degree =
      W + D + 6 * (verticalLines i).degree + constantLine.degree + (errorRootLines i).degree) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).degree / 756 =
      (7/12 : ℝ) * W - (5/12 : ℝ) * D := by
  rw [correctedLine_RR_degree target roots verticalLines constantLine errorTarget errorRootLines
    W D hTarget hRoots]
  ring

end ArithCoh.Parshin.PrymCorrelatedPacket
