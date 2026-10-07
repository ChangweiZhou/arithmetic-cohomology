import RequestProject.Parshin.MetrizedLine
import Mathlib.Tactic

/-!
# Actual metrized fractional-ideal packet

The input lines are genuine nonzero fractional ideals with metrics, rather
than assigned degrees. Tensor powers, duals and finite products construct the
packet line itself. Its degree formula follows from multiplicativity of
fractional-ideal norms. This does not produce the geometric coefficient
sheaves or identify these lattices with their determinant of cohomology.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors
open NumberField

namespace ArithCoh.Parshin.MetrizedFractionalLine

variable {K : Type*} [Field K] [NumberField K]

def unit : MetrizedFractionalLine K where
  lattice := 1
  lattice_ne_zero := one_ne_zero
  logMetric _ := 0

@[simp] theorem unit_degree : (unit : MetrizedFractionalLine K).degree = 0 := by
  simp [degree, unit]

def dual (L : MetrizedFractionalLine K) : MetrizedFractionalLine K where
  lattice := L.lattice⁻¹
  lattice_ne_zero := inv_ne_zero L.lattice_ne_zero
  logMetric w := -L.logMetric w

@[simp] theorem dual_degree (L : MetrizedFractionalLine K) :
    L.dual.degree = -L.degree := by
  unfold degree dual
  rw [map_inv₀, Rat.cast_inv, Real.log_inv]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- A tensor power, constructed recursively from actual lattices. -/
def tensorPower (L : MetrizedFractionalLine K) : ℕ → MetrizedFractionalLine K
  | 0 => unit
  | n+1 => (tensorPower L n).tensor L

@[simp] theorem tensorPower_degree (L : MetrizedFractionalLine K) (n : ℕ) :
    (L.tensorPower n).degree = (n : ℝ)*L.degree := by
  induction n with
  | zero => simp [tensorPower]
  | succ n ih => rw [tensorPower, tensor_degree, ih]; push_cast; ring

/-- The finite tensor product has an actual product lattice and sum metric. -/
def finiteTensor {I : Type*} [Fintype I] (L : I → MetrizedFractionalLine K) :
    MetrizedFractionalLine K where
  lattice := ∏ i, (L i).lattice
  lattice_ne_zero := Finset.prod_ne_zero_iff.mpr (fun i _ => (L i).lattice_ne_zero)
  logMetric w := ∑ i, (L i).logMetric w

@[simp] theorem finiteTensor_degree {I : Type*} [Fintype I]
    (L : I → MetrizedFractionalLine K) :
    (finiteTensor L).degree = ∑ i, (L i).degree := by
  unfold degree finiteTensor
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro i _
    exact ne_of_gt (L i).norm_pos

end ArithCoh.Parshin.MetrizedFractionalLine

namespace ArithCoh.Parshin.PrymAdelicPacket

variable {K : Type*} [Field K] [NumberField K]
open MetrizedFractionalLine

/-- The actual determinant-cohomology tensor combination, for any finite
root index set. The target exponent is its cardinality. -/
def fractionalPacket {I : Type*} [Fintype I]
    (target : MetrizedFractionalLine K) (roots : I → MetrizedFractionalLine K) :
    MetrizedFractionalLine K :=
  (target.tensorPower (Fintype.card I)).tensor
    (finiteTensor (fun i => ((roots i).dual).tensorPower 6))

theorem fractionalPacket_degree {I : Type*} [Fintype I]
    (target : MetrizedFractionalLine K) (roots : I → MetrizedFractionalLine K) :
    (fractionalPacket target roots).degree =
      (Fintype.card I : ℝ)*target.degree - 6*∑ i, (roots i).degree := by
  simp only [fractionalPacket, tensor_degree, tensorPower_degree,
    finiteTensor_degree, dual_degree, Nat.cast_ofNat]
  simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

theorem fractionalPacket_degree_63
    (target : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K) :
    (fractionalPacket target roots).degree =
      63*target.degree - 6*∑ i, (roots i).degree := by
  simpa using fractionalPacket_degree target roots

theorem fractionalPacket_normalized_degree_63
    (target : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K) :
    (fractionalPacket target roots).degree / 63 =
      target.degree - (2/21:ℝ)*∑ i, (roots i).degree := by
  rw [fractionalPacket_degree_63]
  ring

/-- Change only the norm of the generic basis, retaining the integral lattice.
Unlike a coordinate change, this is a genuine change of metric and degree. -/
def metricShift (L : MetrizedFractionalLine K) (a : InfinitePlace K → ℝ) :
    MetrizedFractionalLine K where
  lattice := L.lattice
  lattice_ne_zero := L.lattice_ne_zero
  logMetric w := L.logMetric w + a w

theorem metricShift_degree (L : MetrizedFractionalLine K)
    (a : InfinitePlace K → ℝ) :
    (metricShift L a).degree = L.degree - ∑ w, (w.mult:ℝ)*a w := by
  unfold degree metricShift
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- The already established symmetric-quotient convention changes the full
packet log metric by N log 2 at each embedding, rather than leaving it implicit. -/
def symmetricPacket {I : Type*} [Fintype I]
    (target : MetrizedFractionalLine K) (roots : I → MetrizedFractionalLine K) :
    MetrizedFractionalLine K :=
  metricShift (fractionalPacket target roots)
    (fun _ => (Fintype.card I:ℝ)*Real.log 2)

theorem symmetricPacket_degree {I : Type*} [Fintype I]
    (target : MetrizedFractionalLine K) (roots : I → MetrizedFractionalLine K) :
    (symmetricPacket target roots).degree =
      (fractionalPacket target roots).degree -
        (Fintype.card I:ℝ)*(∑ w : InfinitePlace K, (w.mult:ℝ))*Real.log 2 := by
  rw [symmetricPacket, metricShift_degree]
  simp_rw [← Finset.sum_mul]
  ring

theorem symmetricPacket_normalized_degree_63
    (target : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K) :
    (symmetricPacket target roots).degree / 63 =
      target.degree - (2/21:ℝ)*∑ i, (roots i).degree -
        (∑ w : InfinitePlace K, (w.mult:ℝ))*Real.log 2 := by
  rw [symmetricPacket_degree, fractionalPacket_degree_63]
  norm_num [Fintype.card_fin]
  ring

end ArithCoh.Parshin.PrymAdelicPacket
